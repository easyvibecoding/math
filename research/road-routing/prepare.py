"""Convert the original DIMACS10 road topologies to a unit-length edge file."""

import argparse
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from scipy.io import mmread
from scipy.sparse import csr_matrix, triu


DATASETS = {
    "luxembourg_osm": (114599, 119666),
    "belgium_osm": (1441295, 1549970),
    "netherlands_osm": (2216688, 2441238),
}


def prepare(data_dir, out_dir, name):
    n, m = DATASETS[name]
    with ZipFile(data_dir / f"{name}.zip") as archive, archive.open(f"{name}.mtx") as data:
        matrix = csr_matrix(mmread(data))
    matrix.sum_duplicates()
    matrix.eliminate_zeros()
    if matrix.shape != (n, n) or matrix.nnz != 2 * m or (matrix != matrix.T).nnz or matrix.diagonal().any():
        raise ValueError(f"{name} differs from the documented simple undirected graph")
    upper = triu(matrix, k=1, format="coo")
    destination = out_dir / f"{name}.bin"
    with destination.open("wb") as stream:
        np.asarray([n, m], dtype="<i4").tofile(stream)
        np.column_stack((upper.row, upper.col)).astype("<i4", copy=False).tofile(stream)
    print(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_dir", type=Path)
    parser.add_argument("out_dir", type=Path)
    parser.add_argument("--datasets", choices=DATASETS, nargs="+", default=list(DATASETS))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for name in args.datasets:
        prepare(args.data_dir, args.out_dir, name)


if __name__ == "__main__":
    main()
