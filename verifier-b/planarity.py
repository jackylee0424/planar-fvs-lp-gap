"""Path addition on biconnected blocks. All faces use oriented boundary walks."""


def components(adj, vertices):
    unseen = set(vertices)
    while unseen:
        root = min(unseen)
        part = {root}
        stack = [root]
        unseen.remove(root)
        while stack:
            new = adj[stack.pop()] & unseen
            unseen -= new
            part.update(new)
            stack.extend(sorted(new))
        yield part


def path_between(adj, start, end, allowed):
    parent = {start: None}
    stack = [start]
    while stack:
        u = stack.pop()
        if u == end:
            path = []
            while u is not None:
                path.append(u)
                u = parent[u]
            return path[::-1]
        for v in sorted(adj[u] & allowed):
            if v not in parent:
                parent[v] = u
                stack.append(v)
    raise RuntimeError("missing segment path")


def block(adj, vertices):
    if len(vertices) <= 2:
        return {v: sorted(adj[v] & vertices) for v in vertices}
    for cut in sorted(vertices):
        parts = list(components(adj, vertices - {cut}))
        if len(parts) > 1:
            rotation = {cut: []}
            for part in parts:
                sub = block(adj, part | {cut})
                if sub is None:
                    return None
                rotation[cut].extend(sub.pop(cut))
                rotation.update(sub)
            return rotation

    root = min(vertices)
    a, b = sorted(adj[root] & vertices)[:2]
    cycle = [root] + path_between(adj, a, b, vertices - {root})
    faces = [cycle, cycle[::-1]]
    embedded = set(cycle)
    used = {tuple(sorted((v, cycle[i-1]))) for i, v in enumerate(cycle)}
    while True:
        segments = []
        for u in sorted(embedded):
            for v in sorted(adj[u] & embedded):
                if u < v and (u, v) not in used:
                    segments.append(({u, v}, set()))
        for part in components(adj, vertices - embedded):
            attachments = set.union(*(adj[v] for v in part)) & embedded
            segments.append((attachments, part))
        if not segments:
            break
        options = [([i for i, face in enumerate(faces) if att.issubset(face)],
                     att, part) for att, part in segments]
        # Demoucron's rule: handle a forced segment first. If all have
        # multiple admissible faces, either side of a chosen segment works.
        eligible, att, part = min(options, key=lambda item: len(item[0]))
        if not eligible:
            return None
        face = faces.pop(eligible[0])
        u, v = sorted(att)[:2]
        if part:
            first = min(adj[u] & part)
            path = [u] + path_between(adj, first, v, part | {v})
        else:
            path = [u, v]
        i = face.index(u)
        face = face[i:] + face[:i]
        j = face.index(v)
        faces.extend([face[:j] + path[:0:-1], path[:-1] + face[j:]])
        embedded.update(path)
        used.update(tuple(sorted(edge)) for edge in zip(path, path[1:]))
    turns = {v: {} for v in vertices}
    for face in faces:
        for i, v in enumerate(face):
            turns[v][face[i-1]] = face[(i+1) % len(face)]
    rotation = {}
    for v, turn in turns.items():
        start = min(turn)
        order = [start]
        for _ in range(len(turn)-1):
            order.append(turn[order[-1]])
        rotation[v] = order
    return rotation


def embedding(adj):
    rotation = [[] for _ in adj]
    for component in components(adj, range(len(adj))):
        result = block(adj, component)
        if result is None:
            return None
        for v, order in result.items():
            rotation[v] = order
    check_rotation(adj, rotation)
    return rotation


def check_rotation(adj, rotation):
    for v, order in enumerate(rotation):
        if len(order) != len(adj[v]) or set(order) != adj[v]:
            raise RuntimeError("bad rotation")
    for part in components(adj, range(len(adj))):
        darts = {(v, w) for v in part for w in adj[v]}
        edges = len(darts) // 2
        faces = int(not darts)
        while darts:
            start = next(iter(darts))
            u, v = start
            while True:
                darts.remove((u, v))
                order = rotation[v]
                u, v = v, order[(order.index(u)+1) % len(order)]
                if (u, v) == start:
                    break
            faces += 1
        if len(part) - edges + faces != 2:
            raise RuntimeError("rotation fails Euler check")


def certificate(adj):
    result = embedding(adj)
    if result is not None:
        return {"rotation_system": result}
    # A minimal nonplanar edge set is a subdivision by Kuratowski's theorem.
    sub = [row.copy() for row in adj]
    for u, row in enumerate(adj):
        for v in sorted(row):
            if u < v:
                sub[u].remove(v)
                sub[v].remove(u)
                if embedding(sub) is not None:
                    sub[u].add(v)
                    sub[v].add(u)
    branch = {v for v, row in enumerate(sub) if len(row) > 2}
    paths = []
    for u in sorted(branch):
        for v in sorted(sub[u]):
            path = [u, v]
            while path[-1] not in branch:
                a, b = path[-2:]
                path.append(next(iter(sub[b] - {a})))
            if u < path[-1]:
                paths.append(path)
    ends = {(p[0], p[-1]) for p in paths}
    internal = [v for p in paths for v in p[1:-1]]
    if len(ends) != len(paths) or len(set(internal)) != len(internal):
        raise RuntimeError("bad subdivision paths")
    if len(branch) == 5 and len(ends) == 10:
        kind = "K5"
    else:
        side = {b for a, b in ends if a == min(branch)}
        other = branch - side
        if len(side) != 3 or len(other) != 3 or len(ends) != 9 or any(
                (a in side) == (b in side) for a, b in ends):
            raise RuntimeError("invalid obstruction")
        kind = "K3,3"
    return {"kuratowski": {"type": kind, "paths": paths}}
