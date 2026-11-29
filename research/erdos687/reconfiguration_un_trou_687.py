"""Explore the component reachable by single-row moves with at most one hole."""

import json
from collections import Counter, deque
from pathlib import Path

from extensions_semences_687 import first_primes


def component(start, height, primes, residues, visit=None):
    universe = (1 << height) - 1
    masks = []
    for p in primes:
        periodic = sum(1 << i for i in range(0, height, p))
        masks.append([(periodic << ((r - start) % p)) & universe for r in range(p)])
    active = set()
    while True:
        rows = sorted(active)
        frozen = [i for i in range(len(primes)) if i not in active]
        fixed = twice = 0
        for i in frozen:
            row = masks[i][residues[i]]
            twice |= fixed & row
            fixed |= row
        private = {i: masks[i][residues[i]] & ~twice for i in frozen}
        initial = tuple(residues[i] for i in rows)
        todo = deque([initial])
        seen = {initial}
        holes = Counter()
        transitions = 0
        while todo:
            state = todo.popleft()
            chosen = [masks[i][r] for i, r in zip(rows, state)]
            prefix = [0]
            for row in chosen:
                prefix.append(prefix[-1] | row)
            missing = universe & ~(fixed | prefix[-1])
            if not missing:
                answer = list(residues)
                for i, r in zip(rows, state):
                    answer[i] = r
                return {"witness": answer}
            assert missing.bit_count() == 1
            point = start + missing.bit_length() - 1
            holes[point] += 1
            # Until a zero-private row is encountered, a permissible
            # change must hit the unique hole. A zero-private row can
            # cover it immediately, so it suffices to explore this move.
            unlock = [i for i in frozen if (private[i] & ~prefix[-1]).bit_count() <= 1]
            if unlock:
                active.update(unlock)
                break
            suffix = 0
            for j in reversed(range(len(rows))):
                i = rows[j]
                loss = chosen[j] & ~(fixed | prefix[j] | suffix)
                suffix |= chosen[j]
                if loss.bit_count() > 1:
                    continue
                nxt = state[:j] + (point % primes[i],) + state[j+1:]
                transitions += 1
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        else:
            if visit:
                for state in sorted(seen):
                    answer = list(residues)
                    for i, r in zip(rows, state):
                        answer[i] = r
                    visit(answer)
            return {"rows": [primes[i] for i in rows], "states": len(seen),
                    "edges": transitions // 2, "hole_counts": dict(sorted(holes.items()))}


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    primes = first_primes(len(data["residues"]))
    for start in (0, 1):
        result = component(start, 5262, primes, data["residues"])
        print(start, result, flush=True)
