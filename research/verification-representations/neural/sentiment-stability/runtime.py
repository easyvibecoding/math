"""Pinned local Tiny BERT inference and a separate public-asset download path."""

from dataclasses import dataclass
from hashlib import file_digest
from itertools import zip_longest
import math
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


MODEL = "Facececersek/bedrock-sentiment-tiny"
REVISION = "16175109a6e476cee0c388d2aac37429ecf964dd"
ASSETS = {
    "config.json": "efe76cdd235b28b436a154dad5581e3568729a67799849da47164a0a6e57d905",
    "model.safetensors": "31ce2b97c97c29e2196e9764e08151268d07e4a5291433985212c279c68a6c98",
    "tokenizer.json": "8406160b692103eb0af606ffd0d7963678491aa8719a131fd165927e64eb5416",
    "tokenizer_config.json": "91edbef9aca430ab79f741eb292d9cb44966c8520e1bed218a2fa918934ca5c8",
}
DEFAULT_MODEL_DIR = Path(__file__).resolve().parent / ".model"
VERSIONS = {"torch": "2.7.1", "transformers": "4.57.1", "tokenizers": "0.22.1",
            "safetensors": "0.6.2", "huggingface-hub": "0.35.0"}
SEQUENCE_LENGTH = 64
BATCH_SIZE = 8
LABELS = ("NEGATIVE", "POSITIVE")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def verify_assets(directory):
    for name, expected in ASSETS.items():
        path = directory / name
        if not path.is_file() or digest(path) != expected:
            raise ValueError(f"模型檔案 {path} 缺少或 SHA-256 不符。請先執行 --fetch-model。")
    extra = sorted({path.name for path in directory.iterdir()} - ASSETS.keys())
    if extra:
        raise ValueError(f"模型資料夾應只放四個固定檔案，讀到其他項目 {', '.join(extra)}。")


def fetch_assets(directory):
    directory.mkdir(parents=True, exist_ok=True)
    base = f"https://huggingface.co/{MODEL}/resolve/{REVISION}"
    with TemporaryDirectory(dir=directory.parent) as staging:
        for name, expected in ASSETS.items():
            destination = directory / name
            if destination.is_file() and digest(destination) == expected:
                continue
            path = Path(staging) / name
            download = subprocess.run(
                ["curl", "--proto", "=https", "--proto-redir", "=https", "--fail",
                 "--silent", "--show-error", "--location", "--max-time", "120",
                 "--output", str(path), f"{base}/{name}"],
                check=False,
            )
            if download.returncode:
                raise ValueError(f"模型檔案 {name} 下載失敗（curl {download.returncode}）。")
            if digest(path) != expected:
                raise ValueError(f"下載檔案 {name} 的 SHA-256 與固定版本不符。")
            path.replace(destination)
    verify_assets(directory)


@dataclass(frozen=True)
class Score:
    negative: float
    positive: float

    @property
    def label(self):
        return LABELS[int(self.positive > self.negative)]

    def margin_to(self, label):
        margin = self.positive - self.negative
        return margin if label == "POSITIVE" else -margin

    def describe(self):
        return {
            "label": self.label,
            "logits": {"NEGATIVE": self.negative, "POSITIVE": self.positive},
            "logit_margin": abs(self.positive - self.negative),
        }


class BertRuntime:
    def __init__(self, directory=DEFAULT_MODEL_DIR):
        from importlib.metadata import version
        import os

        verify_assets(directory)
        self.versions = {package: version(package) for package in VERSIONS}
        for package, expected in VERSIONS.items():
            if self.versions[package].split("+", 1)[0] != expected:
                raise ValueError(f"{package} 需要 {expected}，目前為 {self.versions[package]}。"
                                 "請依 requirements.txt 安裝。")
        os.environ["HF_HUB_OFFLINE"] = "1"
        os.environ["HF_HUB_DISABLE_TELEMETRY"] = "1"
        os.environ["TOKENIZERS_PARALLELISM"] = "false"
        import torch
        from transformers import AutoModelForSequenceClassification, AutoTokenizer

        self.torch = torch
        torch.set_num_threads(1)
        torch.use_deterministic_algorithms(True)
        torch.set_float32_matmul_precision("highest")
        local = {"local_files_only": True, "trust_remote_code": False}
        self.tokenizer = AutoTokenizer.from_pretrained(directory, use_fast=True, **local)
        self.model, loading_info = AutoModelForSequenceClassification.from_pretrained(
            directory, use_safetensors=True, dtype=torch.float32,
            attn_implementation="eager", output_loading_info=True, **local,
        )
        if any(loading_info.values()) or self.model.config.id2label != dict(enumerate(LABELS)):
            raise ValueError("模型權重或標籤和固定版不符。")
        self.model.cpu().eval()
        self.pad_id = self.tokenizer.pad_token_id
        self.filler = self.encode([""])[0]

    def describe(self, *, packed=False):
        slot_rule = "sum((i+1)*token_id for i,token_id in enumerate(ids)) mod batch_size"
        return {
            "model": MODEL, "revision": REVISION, "artifacts_sha256": ASSETS,
            "dtype": "float32", "device": "cpu", "torch_threads": 1, "attention": "eager",
            "batch_size": BATCH_SIZE, "sequence_length": SEQUENCE_LENGTH,
            "padding": "right", "truncate": False, "tie_label": "NEGATIVE",
            "batch_slot": "packed in input order" if packed else slot_rule,
            "packages": self.versions,
        }

    def encode(self, texts):
        rows = self.tokenizer(
            texts, add_special_tokens=True, padding=False, truncation=False, verbose=False,
            return_attention_mask=False, return_token_type_ids=False,
        )["input_ids"]
        for text, row in zip(texts, rows, strict=True):
            if len(row) > SEQUENCE_LENGTH:
                raise ValueError(f"句子分詞後有 {len(row)} 個 token，超出 {SEQUENCE_LENGTH} 個的"
                                 f"上限（含特殊 token）{text!r}。")
        return rows

    @staticmethod
    def lane(ids):
        return sum((position + 1) * token for position, token in enumerate(ids)) % BATCH_SIZE

    def forward(self, rows):
        torch = self.torch
        token_ids = torch.full((BATCH_SIZE, SEQUENCE_LENGTH), self.pad_id, dtype=torch.long, device="cpu")
        mask = torch.zeros_like(token_ids)
        for slot, row in enumerate(rows):
            token_ids[slot, :len(row)] = torch.tensor(row, dtype=torch.long, device="cpu")
            mask[slot, :len(row)] = 1
        with torch.inference_mode():
            logits = self.model(
                input_ids=token_ids, attention_mask=mask, token_type_ids=torch.zeros_like(mask),
            ).logits.tolist()
        if not all(math.isfinite(value) for row in logits for value in row):
            raise ArithmeticError("模型產生非有限的分數，這次無法判定。")
        return [Score(*row) for row in logits]

    def score(self, texts, *, packed=False):
        """Return scores in input order and the number of padded forward calls."""
        rows = self.encode(texts)
        if packed:
            scores = []
            for start in range(0, len(rows), BATCH_SIZE):
                batch = rows[start:start + BATCH_SIZE]
                logits = self.forward(batch + [self.filler] * (BATCH_SIZE - len(batch)))
                scores.extend(logits[:len(batch)])
            return scores, (len(rows) + BATCH_SIZE - 1) // BATCH_SIZE

        lanes = [[] for _ in range(BATCH_SIZE)]
        for index, row in enumerate(rows):
            lanes[self.lane(row)].append((index, row))
        scores = [None] * len(rows)
        calls = 0
        for laneslice in zip_longest(*lanes):
            logits = self.forward([entry[1] if entry else self.filler for entry in laneslice])
            for entry, score in zip(laneslice, logits, strict=True):
                if entry:
                    scores[entry[0]] = score
            calls += 1
        return scores, calls
