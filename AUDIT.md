# Statement and verification crosswalk

The central theorem is [`Bottom.Graph.reduction`](lean/Reduction.lean). It takes a simple graph on $n$ labelled vertices and $k\ge3$. Write $M=n+2$. The generated layout has legal quotas; **every** choice of which slot labels are low subject to those quotas has the claimed properties. The input to the construction is not a solution of Clique.

## From the paper to Lean

| Paper step | Checked statements and scope |
|---|---|
| Model | [Market](lean/Market.lean): the two copies of `Person` are the two sides. Rank 0 means unacceptable and larger positive ranks are better. `mBase` and `wBase` take only type labels. `named` is either empty or a single man. `wr` overrides only his score, from 3 to 1. `strict_last` checks that every other acceptable man remains strictly better. `reciprocal` checks both directions. |
| Weak stability | [Market](lean/Market.lean), `all_pairs`: a bijection between the sides is acceptable and stable exactly when there is no pair with both strict improvements. Quantifying over the man who currently holds the potential woman misses no pair because the matching is onto. Ties do not block. |
| Unmatched partners | [Cardinality](lean/Cardinality.lean): `Feasible` uses two reciprocal optional mate maps. Each unmatched utility is zero. `Threshold` counts matched men, and `full_threshold` proves feasibility at the full side size iff there is a perfect weakly stable matching. |
| Counts | [Tallies](lean/Tallies.lean): `select_equiv` identifies eligible testers with the disjoint union of the two chosen blocks of copies. Roles remain distinct even when their owner groups coincide. `choose_lows` is independent of the desired solution. |
| Necessity | [Capacities](lean/Capacities.lean): `selector_partner` extracts the chosen man from the private low woman. `slot_partner` uses actual acceptability to obtain a tester from the same channel. `low_must_name` rules out an unexempted low tester via the actual ranks. An injection gives `capacity_necessary`. This proof does not assume that unchosen private matches were guessed correctly. |
| Sufficiency | [Capacities](lean/Capacities.lean): `permute` bijects eligible testers to low slots and their complements to high slots, assuming **equality** of the two low counts. `arranged_stable` checks every type of pair in the constructed matching. |
| Equality channels | [Compare](lean/Compare.lean): `holds_of_both` converts the two inequalities to equal labels. `tight` supplies exact filling on a yes-instance. The sign bit selects which role contributes $M+a$ and which contributes $2M-b$; it does not change the ownership of either role. `comparison_iff` combines both directions. |
| Clique | [Clique](lean/Clique.lean): `holds_from` and `holds_to` prove the equivalence between label consistency and an injective choice of clique vertices. For diagonal equations the same option supplies both roles. Off-diagonal invalid pairs map to a real edge, not a null option. |
| Boundary cases | [Padding](lean/Padding.lean): `padded_iff` proves that appending two fresh adjacent vertices, with no old-new edges, preserves clique existence for $k\ge3$. No hypothesis that the original graph contains an edge is needed. The written proof deals with smaller $k$ by a direct constant-size branch. |
| Type and size control | [Coverage](lean/Coverage.lean) proves all advertised types are populated and lists are nonempty. [Clique](lean/Clique.lean) counts the supplied types, not a minimal partition, and proves the side-size bound. No option or individual exception name becomes a new type. |

## What is outside the kernel

The verifier compiles [all declarations](lean/Audit.lean) from source. It does not formalize the W hierarchy or an abstract running-time model. Use [Downey and Fellows, Corollary 3.2](https://homepages.ecs.vuw.ac.nz/~downey/publications/2.pdf#page=14) for the external W[1]-hardness of Clique. For the implementation, use consecutive indices for each block of copies and take the first $3M$ positions as low in each channel. Evaluating the explicit ranks for all cross pairs requires at most the square of the side-size bound in pair inspections. The number of bits per identifier is logarithmic in the instance size. No search for special labels, stable matchings or clique witnesses is part of the reduction.

The full-instance Python check uses the auxiliary **already edged** source in [Clique](lean/Clique.lean), so it need not append a redundant edge to the triangle. It scans the complete acceptable-pair relation twice, once on a witness and once following a transposition. The small-graph enumeration separately checks projection to the supports of both roles and compares the resulting feasibility relation with direct clique enumeration. The finite checks neither prove nor replace the reduction.

## Raw SAT audit

The independent [SAT script](verification/audit_sat.py) generates very small one- and two-selector markets, including both coinciding and distinct owner groups. The CNF uses a variable per mutually acceptable pair, exactly one partner at each vertex and one clause per possible block. The clause says at least one endpoint gets a partner weakly preferred to the deviation. No capacity or channel test occurs in the CNF. In 198 cases the private-low choices are prescribed; 66 cases leave them free. The script checks every returned matching directly and requires an independent DRAT verification of each unsatisfiable formula. The comparison with label arithmetic is performed afterwards.

Tested with [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical) and [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). From the repository root:

```bash
python3 -B verification/audit_sat.py /path/to/cadical /path/to/drat-trim
```

The script regenerates certificates in a temporary directory, checks them and keeps only the summary. Compare with [sat-output.json](verification/sat-output.json). In this audit, lower rank numbers mean better partners; this reverses the numerical convention in Lean while preserving every comparison.
