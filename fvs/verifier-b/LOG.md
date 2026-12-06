# Verifier B, 2026-12-05

Implemented independently inside this directory, using Python's standard library.
No other verifier or search implementation was inspected. No conjecture search,
Lean check, commit, or publication was performed.

## Verification

Planarity splits connected components at cut vertices, starts each remaining
block with a cycle, and adds paths of segments to admissible faces (Demoucron).
Cyclic neighbor lists are concatenated at cut vertices. The checker traces
every directed edge in its rotation and tests Euler's equation separately on
each component, counting one face for an isolated vertex. On rejection it
greedily removes dispensable edges, follows degree-two chains, and checks the
resulting distinct branch pairs and internally disjoint paths against K5 or
K3,3. Path entries are original vertex IDs in traversal order. The rotation
array is indexed by vertex ID, in a consistent cyclic orientation.

Forest optimization scales all weights by the LCM of their denominators.
Each component uses a path decomposition induced by a breadth-first order.
After each vertex, the DP key is the partition of retained frontier vertices
by connectivity in the induced prefix forest. Skipping a vertex preserves this
partition. Taking it is legal exactly when its retained earlier neighbors
belong to distinct blocks. It joins those blocks. Forgetting a vertex after
its last incident edge preserves all connectivity visible to later vertices.
Thus among equal keys only the greatest prefix weight can matter. The terminal
empty key gives the optimum, and a retained bitmask reconstructs an attainer.
The verifier checks its induced edge count per connected component and its
weight before returning. Runtime and memory are exponential in frontier width.
There is no cutoff or approximation. Dense nonplanar inputs can also incur many
planarity checks during certificate extraction.

## Controls and timings

The eight fixed expectations are in controls/expected.json, in the field
order specified by run_controls.FIELDS. Cube and dodecahedron uniform values
are frozen SPEC controls. A clique permits at most two vertices, K3,3 permits
at most one vertex on one side, a tree permits all vertices, and a cycle
requires omitting one. Independent enumeration checks every control, including
the perturbed cube, and seeded weighted instances through n=22. The oracle
visits all masks, testing connectivity by graph traversal. The pytest suite
passed all 25 cases on Python 3.12.3.

Measured median in-process times over seven sequential calls (milliseconds),
including parsing, hashing, certificates and optimization. Q3 0.396,
dodecahedron 2.972, K4 0.112, K3,3 0.626, tree 0.140, C5 0.120,
K5 0.637, perturbed Q3 0.336. The reproducible benchmark uses grids with
random vertical-edge deletions, a retained spanning tree, shuffled labels,
and random integer weights from 1 through 9. Seed is 20261205+n. Results
(n, m, ratio, ms) were (30,46,153/128,3.027), (40,61,201/175,5.501),
and (60,95,287/253,27.038). These are narrow grids and do not measure
worst-case performance for graphs of these orders.

## SPEC conventions requiring clarification

- Hash preimage is unspecified. We hash the original file bytes.
- Rational string grammar and canonical output spelling are unspecified.
  Input accepts signed decimal integers and fractions with unsigned positive
  denominators, subject to nonnegative value. Output uses reduced fractions
  and writes whole numbers as integer strings.
- The witness schema permits nonnegative weights, while the dual excludes
  the zero vector. All-zero weights (including empty input vectors) are INVALID.
- For malformed witnesses, fields that cannot be evaluated are null. Valid
  simple graph/weight inputs outside the graph class still receive both
  property checks, a planarity certificate and the exact forest optimum.
  Read failures and internal failures produce ERROR.
- Certificate field names and tie breaking are unspecified. Outputs use
  rotation_system or kuratowski. Any maximizing forest suffices.
