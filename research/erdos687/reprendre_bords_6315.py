"""Extend or independently verify a weighted branching tree for one pinned endpoint."""
import argparse
from collections import deque
import json
from pathlib import Path

from arbre_poids_687 import certify, inspect, open_leaves, split
from elimination_terminale_687 import read_witness
from inspecter_bords_6315 import instance


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("first", type=int, choices=(0, 1))
    parser.add_argument("file", type=Path)
    parser.add_argument("--nodes", type=int, default=0, help="additional LP calls")
    args = parser.parse_args()
    if args.nodes < 0:
        parser.error("--nodes must be nonnegative")
    anchor, primes = read_witness(Path("Plein1583_6315.lean"))
    sites, cells = instance(anchor, primes, args.cutoff, args.first)
    choices = {p: set(rows) for p, rows in cells.items()}
    tree = json.loads(args.file.read_text()) if args.file.exists() else {}
    certify(tree, cells, choices, set(sites))
    queue = deque([(tree, choices)])
    remaining = args.nodes
    while queue and remaining:
        node, domain = queue.popleft()
        if not node:
            node.update(inspect(sites, cells, domain))
            remaining -= 1
            if "prime" in node:
                node["children"] = [{}, {}]
        if "children" in node:
            parts = split(domain, node["prime"], node["residues"])
            queue.extend(zip(node["children"], parts, strict=True))
    leaves, covers = certify(tree, cells, choices, set(sites))
    if remaining < args.nodes:
        temp = args.file.with_suffix(".tmp")
        temp.write_text(json.dumps(tree, separators=(",", ":"))+"\n")
        temp.replace(args.file)
    print(f"cutoff={args.cutoff}, first={args.first}, separated={leaves}, "
          f"covers={covers}, open={open_leaves(tree)}")


if __name__ == "__main__":
    main()
