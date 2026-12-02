"""Finite replacements at numbered, non-overlapping spans of the original text."""

from dataclasses import dataclass
from itertools import combinations, product
from math import prod
import re


# Printable ASCII with no square brackets, so the pinned BERT tokenizer cannot
# extract a special token before lowercasing. Newlines and Unicode use enumeration.
CASE_ALPHABET = re.compile(r"[\x20-\x5a\x5c\x5e-\x7e]*")


@dataclass(frozen=True)
class Site:
    number: int
    start: int
    end: int
    choices: tuple[str, ...]


@dataclass(frozen=True)
class Query:
    sentence: str
    sites: tuple[Site, ...]

    @classmethod
    def parse(cls, sentence, replacements):
        if not isinstance(sentence, str) or not sentence.strip():
            raise ValueError("原句必須是含文字的字串。")
        if not isinstance(replacements, dict):
            raise ValueError("replacements 必須是以位置編號為鍵、字串陣列為值的物件。")
        spans = list(re.finditer(r"\S+", sentence))
        sites = []
        for key, alternatives in replacements.items():
            if not isinstance(key, str) or not re.fullmatch(r"[1-9][0-9]*", key):
                raise ValueError(f"位置必須是從 1 開始的編號，收到 {key!r}。")
            number = int(key)
            if number > len(spans):
                raise ValueError(f"位置 {number} 超出原句範圍（共 {len(spans)} 個位置）。")
            if not isinstance(alternatives, list) or not all(
                isinstance(text, str) for text in alternatives
            ):
                raise ValueError(f"位置 {number} 的替換必須是字串陣列。")
            match = spans[number - 1]
            choices = tuple(dict.fromkeys((match[0], *alternatives)))
            if len(choices) > 1:
                sites.append(Site(number, *match.span(), choices))
        return cls(sentence, tuple(sorted(sites, key=lambda site: site.number)))

    def describe(self):
        return {
            "sentence": self.sentence,
            "sites": [
                {"position": site.number, "original": site.choices[0],
                 "alternatives": list(site.choices[1:])}
                for site in self.sites
            ],
        }

    def counts_by_distance(self):
        counts = [1]
        for site in self.sites:
            counts.append(0)
            for distance in range(len(counts) - 1, 0, -1):
                counts[distance] += (len(site.choices) - 1) * counts[distance - 1]
        return counts

    def render(self, edits):
        parts = []
        end = 0
        for site, replacement in edits:
            parts.extend((self.sentence[end:site.start], replacement))
            end = site.end
        parts.append(self.sentence[end:])
        return "".join(parts)


@dataclass(frozen=True)
class ChoiceGroup:
    first: str
    size: int


@dataclass(frozen=True)
class Candidate:
    text: str
    edits: tuple[tuple[Site, str], ...]
    size: int

    def changes(self):
        return [
            {"position": site.number, "before": site.choices[0], "after": choice}
            for site, choice in self.edits
        ]


@dataclass(frozen=True)
class Plan:
    query: Query
    groups: tuple[tuple[ChoiceGroup, ...], ...]
    method: str
    reason: str

    @property
    def representatives(self):
        return prod(map(len, self.groups))

    def candidates(self):
        """Enumerate representatives in order of minimum edits in their class."""
        editable = [index for index, groups in enumerate(self.groups) if len(groups) > 1]
        base_sizes = [groups[0].size for groups in self.groups]
        base_weight = prod(base_sizes)
        for distance in range(len(editable) + 1):
            for indices in combinations(editable, distance):
                unchanged_weight = base_weight // prod(base_sizes[i] for i in indices)
                for changes in product(*(self.groups[i][1:] for i in indices)):
                    edits = tuple(
                        (self.query.sites[i], group.first)
                        for i, group in zip(indices, changes, strict=True)
                    )
                    yield Candidate(
                        self.query.render(edits), edits,
                        unchanged_weight * prod(group.size for group in changes),
                    )


def make_plan(query, method):
    if method == "exhaustive":
        reason = "requested_enumeration"
    elif not CASE_ALPHABET.fullmatch(query.sentence) or any(
        not CASE_ALPHABET.fullmatch(text) for site in query.sites for text in site.choices
    ):
        reason = "outside_ascii_case_domain"
    else:
        merged = []
        for site in query.sites:
            buckets = {}
            for choice in site.choices:
                buckets.setdefault(choice.lower(), []).append(choice)
            merged.append(tuple(ChoiceGroup(group[0], len(group)) for group in buckets.values()))
        if any(len(groups) < len(site.choices) for groups, site in zip(merged, query.sites)):
            return Plan(query, tuple(merged), "case-partition", "tokenizer_case_equivalence")
        reason = "no_case_merges"
    return Plan(
        query, tuple(tuple(ChoiceGroup(text, 1) for text in site.choices) for site in query.sites),
        "exhaustive", reason,
    )
