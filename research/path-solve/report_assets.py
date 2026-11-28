"""Generate the report figure and data table from the benchmark receipt."""

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter


HERE = Path(__file__).resolve().parent
DATASET_LABELS = {
    "Gleich/minnesota": "Minnesota roads",
    "Newman/power": "Western States power grid",
    "DIMACS10/luxembourg_osm": "Luxembourg roads",
}


def plot(cases, queries, sources, targets):
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})
    figure, axes = plt.subplots(1, 2, figsize=(8.2, 3.65), sharey=True, layout="constrained")
    for axis, dataset in zip(axes, tuple(DATASET_LABELS)[:2]):
        series = sorted((row for row in cases if row["dataset"] == dataset), key=lambda r: r["segments_per_edge"])
        lengths = [row["segments_per_edge"] for row in series]
        for key, label, color, marker in (
            ("full_median_us", "Full SuperLU", "#b35324", "s"),
            ("path_median_us", "Path solver", "#176b76", "o"),
        ):
            axis.plot(lengths, [row[key] for row in series], color=color, marker=marker, linewidth=2.1, label=label)
        axis.set_xscale("log", base=2)
        axis.set_yscale("log")
        axis.set_xticks(lengths, [str(length) for length in lengths])
        axis.set_yticks([50, 100, 300, 1000, 3000, 6000])
        axis.yaxis.set_major_formatter(FuncFormatter(lambda value, _: f"{value:,.0f}"))
        axis.set_ylim(40, 7500)
        axis.grid(axis="y", which="major", alpha=0.2)
        axis.set_title(DATASET_LABELS[dataset], fontsize=12, loc="left", fontweight="bold")
        axis.set_xlabel("Segments per original edge")
    axes[0].set_ylabel("Median query time (µs, log scale)")
    axes[1].legend(loc="upper left", frameon=False)
    figure.suptitle(f"{sources} source vertices and {targets} requested vertices per query · {queries} queries per case",
                    fontsize=11, color="#323d45")
    figure.savefig(HERE / "benchmark-figure.pdf")
    plt.close(figure)


def write_table(cases):
    dataset_names = {
        "Gleich/minnesota": "Minnesota",
        "Newman/power": "Power grid",
        "DIMACS10/luxembourg_osm": "Luxembourg",
    }
    lines = []
    for row in cases:
        if row["segments_per_edge"] == 1 and lines:
            lines.append(r"\addlinespace[3pt]")
        fields = (
            dataset_names[row["dataset"]] if row["segments_per_edge"] == 1 else "",
            str(row["segments_per_edge"]), f'{row["vertices"]:,}', f'{row["core_vertices"]:,}',
            f'{row["full_median_us"]:,.1f}', f'{row["path_median_us"]:,.1f}', f'{row["speedup"]:.3f}×',
        )
        lines.append(" & ".join(fields) + r" \\")
    lines.append(r"\bottomrule")
    (HERE / "benchmark-table.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    result = json.loads((HERE / "benchmark-results.json").read_text(encoding="utf-8"))
    cases = result["cases"]
    plot(cases, result["queries_per_case"], result["sources_per_query"], result["targets_per_query"])
    write_table(cases)


if __name__ == "__main__":
    main()
