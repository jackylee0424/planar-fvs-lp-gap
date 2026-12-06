"""Exact sphere embedding by extension of connected plane subgraphs."""
from itertools import combinations


def components(vertices, adj):
    unseen = set(vertices)
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        part = {root}
        stack = [root]
        while stack:
            new = adj[stack.pop()] & unseen
            unseen -= new
            part.update(new)
            stack.extend(new)
        yield part


def embedding(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def extend(part, used, pending, faces):
        if not pending:
            return faces
        # A remaining bridge (component plus its attachments, or one
        # missing chord) must lie wholly in one current face.
        boundaries = list(map(set, faces))
        best = None

        def consider(attachments, interior):
            nonlocal best
            options = [i for i, vertices in enumerate(boundaries)
                       if attachments <= vertices]
            key = (len(options), -len(attachments), bool(interior))
            if best is None or key < best[0]:
                best = key, options, sorted(attachments), interior
            return bool(options)

        for u, v in sorted(pending):
            if u in used and v in used and not consider({u, v}, set()):
                return None
        for interior in components(part - used, adj):
            attachments = set.union(*(adj[u] for u in interior)) & used
            if not consider(attachments, interior):
                return None

        _, options, ends, interior = best
        a = ends[0]
        if not interior:
            path = ends
        elif len(ends) == 1:
            path = [a, min(adj[a] & interior)]
        else:
            b = ends[1]
            parent = {a: None}
            queue = [a]
            for u in queue:
                if u != a and b in adj[u]:
                    parent[b] = u
                    break
                for v in sorted((adj[u] & interior) - parent.keys()):
                    parent[v] = u
                    queue.append(v)
            path = [b]
            while path[-1] != a:
                path.append(parent[path[-1]])
            path.reverse()

        new_pending = pending - {tuple(sorted(e)) for e in zip(path, path[1:])}
        for i in options:
            face = faces[i]
            rest = faces[:i] + faces[i+1:]
            for j, vertex in enumerate(face):
                if vertex != a:
                    continue
                ring = face[j:] + face[:j]
                if path[-1] not in used:
                    added = [[a, path[-1]]] if len(ring) == 1 else [[a, path[-1]] + ring]
                    result = extend(part, used | set(path), new_pending, rest + added)
                    if result is not None:
                        return result
                else:
                    for k, end in enumerate(ring):
                        if end == path[-1]:
                            added = [ring[:k] + path[:0:-1], path[:-1] + ring[k:]]
                            result = extend(part, used | set(path), new_pending, rest + added)
                            if result is not None:
                                return result
        return None

    faces = []
    for part in components(range(n), adj):
        local = {e for e in edges if e[0] in part}
        if len(part) >= 3 and len(local) > 3 * len(part) - 6:
            return None
        root = min(part)
        result = extend(part, {root}, local, [[root]])
        if result is None:
            return None
        check_faces(part, local, result)
        faces.extend(result)
    return faces


def check_faces(part, edges, faces):
    if len(part) - len(edges) + len(faces) != 2:
        raise RuntimeError("Euler characteristic")
    if not edges:
        if faces != [[min(part)]]:
            raise RuntimeError("isolated vertex face")
        return
    rotations = {v: {} for v in part}
    for face in faces:
        for i, u in enumerate(face):
            a, b = face[i-1], face[(i+1) % len(face)]
            if a in rotations[u]:
                raise RuntimeError("duplicate dart")
            rotations[u][a] = b
    for u, rotation in rotations.items():
        neighbors = {v for v in part if tuple(sorted((u, v))) in edges}
        if neighbors != rotation.keys() or neighbors != set(rotation.values()):
            raise RuntimeError("incorrect darts")
        start = min(neighbors)
        v = rotation[start]
        count = 1
        while v != start:
            count += 1
            v = rotation[v]
        if count != len(neighbors):
            raise RuntimeError("disconnected vertex link")


def planarity(n, edges):
    faces = embedding(n, edges)
    if faces is not None:
        return True, {"faces_by_boundary_walk": faces}
    # Inclusion-minimal nonplanar subgraph is a subdivision by Kuratowski.
    core = set(edges)
    for e in sorted(edges):
        if embedding(n, core - {e}) is None:
            core.remove(e)
    adj = [set() for _ in range(n)]
    for u, v in core:
        adj[u].add(v)
        adj[v].add(u)
    branch = [u for u in range(n) if len(adj[u]) > 2]
    paths = []
    pairs = set()
    for u in branch:
        for v in sorted(adj[u]):
            path = [u, v]
            while len(adj[path[-1]]) == 2:
                path.append(next(iter(adj[path[-1]] - {path[-2]})))
            if path[-1] > u:
                pairs.add((u, path[-1]))
                paths.append(path)
    inside = [v for p in paths for v in p[1:-1]]
    if len(set(inside)) != len(inside) or len(paths) != len(pairs):
        raise RuntimeError("overlapping obstruction paths")
    if len(branch) == 5 and pairs == set(combinations(branch, 2)):
        kind = "K5"
    elif len(branch) == 6 and any(
        pairs == {tuple(sorted((u, v))) for u in side for v in set(branch)-set(side)}
        for side in combinations(branch, 3)
    ):
        kind = "K3,3"
    else:
        raise RuntimeError("unverified obstruction")
    return False, {"subdivision": kind, "paths": paths}
