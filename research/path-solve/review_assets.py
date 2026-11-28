"""Generate figures and tables for the stronger solver comparison."""

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter


HERE = Path(__file__).resolve().parent


def label(road):
    return road["dataset"].split("/")[1].split("_")[0].title()


def figures(roads, control):
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    fig, (road_axis, control_axis) = plt.subplots(1, 2, figsize=(8.4, 3.65), layout="constrained")
    for key, title, color, marker in (
        ("cholmod_selected", "CHOLMOD selected", "#b35324", "s"),
        ("kron_full", "Kron + full recovery", "#67547e", "d"),
        ("kron_sweep", "Kron + two sweeps", "#176b76", "o"),
    ):
        road_axis.plot(
            [label(item) for item in roads], [item["methods"][key]["median_us"] for item in roads],
            color=color, marker=marker, label=title, linewidth=1.7,
        )
    for key, title, color, marker in (
        ("full", "Full interior recovery", "#67547e", "d"),
        ("pairwise", "Pairwise Green's function", "#b35324", "s"),
        ("sweep", "Two sweeps", "#176b76", "o"),
    ):
        control_axis.plot(
            [item["sources"] for item in control], [item["methods"][key]["median_us"] for item in control],
            color=color, marker=marker, label=title, linewidth=1.7,
        )
    for ax in (road_axis, control_axis):
        ax.set_yscale("log")
        ax.yaxis.set_major_formatter(FuncFormatter(lambda value, _: f"{value:,.0f}"))
        ax.grid(axis="y", which="major", alpha=.22)
        ax.set_ylabel("Median time (µs, log scale)")
        ax.legend(loc="upper left", frameon=False, fontsize=8)
    road_axis.set_title("Original road topologies", fontsize=11, loc="left", fontweight="bold")
    control_axis.set_title("Recovery on one 65,537-vertex path", fontsize=11, loc="left", fontweight="bold")
    control_axis.set_xscale("log", base=4)
    counts = [item["sources"] for item in control]
    control_axis.set_xticks(counts, [f"{count:,}" for count in counts])
    control_axis.set_xlabel("Sources and targets per query, each")
    road_axis.tick_params(axis="x", labelrotation=12)
    fig.savefig(HERE / "review-figure.pdf")
    plt.close(fig)


def table(path, rows):
    content = [" & ".join(row) + r" \\" for row in rows]
    content.append(r"\bottomrule")
    (HERE / path).write_text("\n".join(content) + "\n", encoding="utf-8")


def time_ms(road, method):
    return f'{road["methods"][method]["median_us"] / 1000:,.3f}'


def main():
    primary = json.loads((HERE / "review-results.json").read_text())
    roads = list(primary["roads"])
    german_receipt = HERE / "review-germany.json"
    if german_receipt.is_file():
        roads.extend(json.loads(german_receipt.read_text())["roads"])
    figures(roads, primary["shared_path_recovery"])
    table("review-road-table.tex", [
        [label(road), f'{road["vertices"]:,}', f'{road["retained_vertices"]:,}',
         *(time_ms(road, method) for method in ("cholmod_selected", "kron_full", "kron_pairwise", "kron_sweep"))]
        for road in roads
    ])
    table("review-native-table.tex", [
        [label(road), *(time_ms(road, method) for method in ("cholmod_full", "mumps_sparse", "mumps_inverse"))]
        for road in primary["roads"]
    ])


if __name__ == "__main__":
    main()
