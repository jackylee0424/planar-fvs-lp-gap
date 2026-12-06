"""Maximum induced forest by connectivity DP on a vertex-separation ordering."""
from planarity import components


def order_for(adj, part):
    # Try breadth-first layer orders from all roots, minimizing peak frontier.
    best = None
    for root in sorted(part):
        order = [root]
        unseen = part - {root}
        active = set()
        widths = []
        for v in order:
            new = adj[v] & unseen
            unseen -= new
            order.extend(sorted(new, key=lambda w: (len(adj[w]), w)))
        unseen = set(part)
        for v in order:
            unseen.remove(v)
            active.add(v)
            active = {u for u in active if adj[u] & unseen}
            widths.append(len(active))
        score = (max(widths), sum(widths), order)
        if best is None or score < best:
            best = score
    return best[2]


def maximum(adj, weights):
    neighbors = [sum(1 << w for w in row) for row in adj]
    value = mask = 0
    for part in components(adj, range(len(adj))):
        order = order_for(adj, part)
        position = {v: i for i, v in enumerate(order)}
        forget = [0] * len(order)
        for v in order:
            last = max([position[v]] + [position[w] for w in adj[v]])
            forget[last] |= 1 << v
        states = {(): (0, 0)}
        for i, v in enumerate(order):
            bit = 1 << v
            keep = ~forget[i]
            following = {}
            for blocks, record in states.items():
                # A block represents one entire forest component, restricted
                # to vertices still incident to a future edge.
                skipped = tuple(sorted(b & keep for b in blocks if b & keep))
                if skipped not in following or record > following[skipped]:
                    following[skipped] = record
                merged = bit
                separate = []
                for b in blocks:
                    hits = b & neighbors[v]
                    if hits & (hits-1):
                        break  # two neighbors already joined by a path
                    if hits:
                        merged |= b
                    elif b & keep:
                        separate.append(b & keep)
                else:
                    if merged & keep:
                        separate.append(merged & keep)
                    key = tuple(sorted(separate))
                    candidate = (record[0] + weights[v], record[1] | bit)
                    if key not in following or candidate > following[key]:
                        following[key] = candidate
            states = following
        score, chosen = states[()]
        mask |= chosen
        value += score
    forest = [v for v in range(len(adj)) if mask >> v & 1]
    for part in components(adj, forest):
        if sum(len(adj[v] & part) for v in part) != 2*(len(part)-1):
            raise RuntimeError("cyclic maximizing set")
    if sum(weights[v] for v in forest) != value:
        raise RuntimeError("incorrect maximizing weight")
    return value, forest
