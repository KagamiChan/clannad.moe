"""Exact intersections over finite, child-first choice graphs."""


def routes(rows, exits):
    """Intersect mandatory picks and keep a shortest witness per target.

    The save edge links chapters for analysis only. Stop at every script exit.
    """
    results = []
    seen = []
    for index, (key, children) in enumerate(rows):
        if any(j >= index for j in children):
            raise ValueError("Expected children before parents")
        later = set().union(*(seen[j] for j in children))
        if key in later:
            raise ValueError(f"Repeated menu {key}")
        seen.append(later | {key})
        paths = {}
        if key in exits:
            paths[key] = (set(), [])
        else:
            for pick, child in enumerate(children):
                choice = (key, pick)
                for end, (must, path) in results[child].items():
                    required = must | {choice}
                    witness = [choice, *path]
                    previous, shortest = paths.get(end, (required, witness))
                    paths[end] = previous & required, min(shortest, witness, key=len)
        results.append(paths)
    return results
