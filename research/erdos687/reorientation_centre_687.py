"""Repair a protected interval and measure the signs forced by its two sides."""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
import re

from extensions_semences_687 import first_primes, uncovered
from prolonger_orbite_687 import complete
from rejouer_certificats_687 import crt, interval_slices


def planted(path=None):
    source = (path or Path(__file__).with_name("CertificatRayon687.lean")).read_text(encoding="utf-8")
    residue = int(re.search(r"def residue : Nat := (0x[0-9a-f]+)", source)[1],16)
    radius = int(re.search(r"certificate : RayonUnite687.good 1583 (\d+)",source)[1])
    primes = first_primes(250)[1:]
    return {p:(residue-radius-1)*pow(2,-1,p)%p for p in primes}


def clauses(rows,h):
    hits = [[] for _ in range(2*h+1)]
    for p,r in rows.items():
        for i in range((r+h)%p, len(hits), p):
            hits[i].append(p)
    assert not hits[h]
    return [(hits[h+j],hits[h-j]) for j in range(1,h+1)]


def force(rows,sites):
    root = {p:p for p in rows}
    def find(p):
        while p != root[p]:
            root[p] = root[root[p]]
            p = root[p]
        return p
    trace = []
    while True:
        previous = len(trace)
        for j,(pos,neg) in enumerate(sites,1):
            a,b = {find(p) for p in pos},{find(p) for p in neg}
            if len(a)==len(b)==1 and a!=b:
                i,k = next(iter(a)),next(iter(b))
                root[i] = k
                trace.append((j,i,k))
        if len(trace)==previous:
            return {p:find(p) for p in rows},trace


def singles(points,labels,rng,protected=True):
    rng.shuffle(labels)
    owner = {}
    def assign(n,seen):
        for p in labels:
            if p in seen or (protected and n%p==0):
                continue
            seen.add(p)
            if p not in owner or assign(owner[p],seen):
                owner[p] = n
                return True
        return False
    if all(assign(n,set()) for n in points):
        return {p:n%p for p,n in owner.items()}
    return None


def covered_radius(rows):
    j = 1
    while all(any(n%p==r for p,r in rows.items()) for n in (j,-j)):
        j += 1
    return 2*j-1


def repair(rows,half,rounds,rng):
    ps = list(rows)
    counts = Counter(side[0] for pair in clauses(rows,half) for side in pair if len(side)==1)
    light = [p for p in ps if counts[p]<=1]
    doubles = [p for p in ps if counts[p]==2]
    for i in range(rounds):
        chosen = light + rng.sample(doubles,min(i%6,len(doubles)))
        rng.shuffle(chosen)
        active = set(chosen)
        fixed = [p for p in ps if p not in active]
        points = [n for n in uncovered(-half,half+1,fixed,[rows[p] for p in fixed]) if n]
        packets = complete(points,chosen,rng=rng)
        if packets is None or any(r==0 for _,r in packets):
            continue
        update = dict(packets)
        rest = [n for n in points if all(n%p!=r for p,r in packets)]
        other = singles(rest,[p for p in chosen if p not in update],rng)
        if other is not None:
            result = rows | update | other
            assert all(result.values()) and covered_radius(result)>=2*half+1
            return result
    return None


def optimize(rows,half,first,seconds,rng,protected=True):
    import highspy
    early = [p for p in rows if p<=first]
    late = [p for p in rows if p>first]
    points = [n for n in uncovered(-half,half+1,early,[rows[p] for p in early]) if n or not protected]
    model = highspy.Highs()
    for key,value in (("output_flag",False),("threads",1),("time_limit",seconds),
                      ("objective_target",len(late)+0.5),("mip_rel_gap",0)):
        model.setOptionValue(key,value)
    packet = {}
    hits = defaultdict(list)
    warm = []
    for p in late:
        groups = defaultdict(list)
        for n in points:
            if n%p or not protected:
                groups[n%p].append(n)
        used = []
        for r,group in groups.items():
            if len(group)<2:
                continue
            v = model.addBinary(obj=1)
            packet[p,r] = v
            used.append(v)
            warm.append(float(rows[p]==r))
            for n in group:
                hits[n].append(v)
        if used:
            model.addConstr(model.qsum(used)<=1)
    for n in points:
        single = model.addBinary(obj=1)
        model.addConstr(single+model.qsum(hits[n])>=1)
        warm.append(float(all(not warm[int(i)] for i in hits[n])))
    start = highspy.HighsSolution()
    start.col_value = warm
    model.setSolution(start)
    model.run()
    val = model.getSolution()
    if not val.value_valid:
        return None
    chosen = {p:r for (p,r),v in packet.items() if val.col_value[int(v)]>0.5}
    rest = [n for n in points if all(n%p!=r for p,r in chosen.items())]
    spare = [p for p in late if p not in chosen]
    print(f"prefix {first}: {len(rest)} single sites for {len(spare)} labels",flush=True)
    if len(rest)>len(spare):
        return None
    other = singles(rest,spare,rng,protected)
    if other is None:
        return None
    result = rows | chosen | other
    assert covered_radius(result)>=2*half+1
    assert protected or 0 in result.values()
    return result


def full_certificate(rows):
    from rejouer_certificats_687 import generate
    def hit(n):
        return any(n%p==r for p,r in rows.items())
    assert hit(0)
    lo,hi = 0,0
    while hit(lo-1):
        lo -= 1
    while hit(hi+1):
        hi += 1
    h = 2*(hi-lo+1)+1
    residues = [1]+[(2*r-2*lo+2)%p for p,r in rows.items()]
    data = {"250":{"x":1583,"Y":h,"residues":residues}}
    name = f"Plein1583_{h}"
    return name,generate(data,[250],name,64)


def certificate(rows,radius):
    cut = max(rows)
    center = radius+1
    residues = {2:1} | {p:(center+2*r)%p for p,r in rows.items()}
    assert center%2==0
    modulus = crt(list(residues), list(residues.values()))
    stop = 2*radius+2
    witness = [0]*stop
    for p,r in reversed(list(residues.items())):
        for n in range(1+(r-1)%p,stop,p):
            witness[n] = p
    assert [n for n in range(1,stop) if not witness[n]]==[center]
    left,lt = interval_slices(cut,cut.bit_length(),witness,1,center,64)
    right,rt = interval_slices(cut,cut.bit_length(),witness,center+1,stop,64)
    name = f"Rayon{cut}_{radius}"
    header = ["import RayonDiviseur687",f"namespace {name}","open TemoinIntervalle687",
              "set_option maxRecDepth 32768","set_option maxHeartbeats 16000000",
              f"private def residue : Nat := {modulus:#x}"]
    return "\n".join(header+left+right+[
        f"theorem certificate : RayonUnite687.good {cut} {radius} :=",
        f"  RayonDiviseur687.from_slices (a := residue) (by decide +kernel) {lt} {rt}",
        f"end {name}",f"#print axioms {name}.certificate",""])


def rigidity_certificate(rows,trace):
    """Every join is independently checked against all 249 actual prime rows."""
    def label(p):
        return f"(Tree.leaf {p})"
    names = {p:label(p) for p in rows}
    out = ["import RigiditeSignes687","namespace Rigidite1583","open RigiditeSignes687",
           "set_option maxRecDepth 32768","set_option maxHeartbeats 32000000",
           "def palette : Rows := ["+",".join(f"({p},{r})" for p,r in rows.items())+"]"]
    for i,(j,p,q) in enumerate(trace):
        a,b = names.pop(p),names.pop(q)
        out.append(f"private def t{i} := Tree.join {j} {a} {b}")
        names[q] = f"t{i}"
    top, = names.values()
    out += [f"private theorem checked : {top}.check palette 1522=true := by decide +kernel",
            f"private theorem allRows : palette.all (fun r => {top}.labels.contains r.1)=true := by decide +kernel",
            "theorem rigid (f : ℕ → Bool) (cover : ∀ j, 0<j → j≤1522 → both palette j f=true) :",
            "    ∃ b, ∀ r ∈ palette, f r.1=b := by",
            f"  obtain ⟨b,eqn⟩ := uniform {top} f checked cover",
            "  exact ⟨b,fun r hr => eqn r.1 (by simpa using List.all_eq_true.mp allRows r hr)⟩",
            "private theorem dead (b : Bool) : both palette 1529 (fun _ => b)=false := by",
            "  cases b <;> decide +kernel",
            "theorem no_extension (f : ℕ → Bool) : ¬∀ j, 0<j → j≤1529 → both palette j f=true := by",
            "  intro cover",
            "  obtain ⟨b,eqn⟩ := rigid f (fun j hj le => cover j hj (by omega))",
            "  have central := cover 1529 (by decide) (by decide)",
            "  rw [both_congr (g:=fun _ => b) eqn,dead] at central",
            "  contradiction",
            "end Rigidite1583","#print axioms Rigidite1583.rigid","#print axioms Rigidite1583.no_extension",""]
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds",type=int,default=40)
    parser.add_argument("--seed",type=int,default=687)
    parser.add_argument("--lean",action="store_true")
    parser.add_argument("--prefix",type=int,nargs="*",default=[])
    parser.add_argument("--seconds",type=float,default=12)
    parser.add_argument("--fill",type=Path,help="fill the protected center of this checked witness")
    parser.add_argument("--rigidity",type=Path,help="write the kernel-checkable rigidity tree")
    args = parser.parse_args()
    if args.fill:
        rows = planted(args.fill)
        half = covered_radius(rows)//2
        rng = Random(args.seed)
        for first in args.prefix:
            full = optimize(rows,half,first,args.seconds,rng,False)
            if full is not None:
                name,proof = full_certificate(full)
                print(name,flush=True)
                if args.lean:
                    Path(name+".lean").write_text(proof,encoding="utf-8")
                break
        raise SystemExit
    rows = planted()
    sites = clauses(rows,1529)
    before,_ = force(rows,sites[:1521])
    after,trace = force(rows,sites[:1522])
    assert len(set(before.values()))==2 and len(set(after.values()))==1
    flipped = rows | {1223: -rows[1223]%1223}
    assert covered_radius(flipped)==3043 and covered_radius(rows)==3057
    print("1522 pairs fix all 249 signs up to reflection;",len(trace),"merges",flush=True)
    if args.rigidity:
        args.rigidity.write_text(rigidity_certificate(rows,trace),encoding="utf-8")
    rng = Random(args.seed)
    while True:
        current = covered_radius(rows)
        larger = repair(rows,(current+1)//2,args.rounds,rng)
        if larger is None:
            for first in args.prefix:
                larger = optimize(rows,(current+1)//2,first,args.seconds,rng)
                if larger is not None:
                    break
        if larger is None:
            break
        rows = larger
        print("certifiable radius",covered_radius(rows),flush=True)
    radius = covered_radius(rows)
    if args.lean and radius>3057:
        Path(f"Rayon{max(rows)}_{radius}.lean").write_text(certificate(rows,radius),encoding="utf-8")
