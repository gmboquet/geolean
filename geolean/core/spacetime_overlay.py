"""Exact rational intersections in a two-space, one-time finite-volume mesh.

Adapted from SciCert's MIT-licensed spacetime_mesh.py at 51274a03983f.
"""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush

from .errors import require

ZERO = Fraction(0)


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _det(a, b, c, origin):
    return _dot(_sub(a, origin), _cross(_sub(b, origin), _sub(c, origin)))


@dataclass(frozen=True)
class Element:
    cell: str
    vertices: tuple
    faces: tuple
    planes: tuple
    lower: tuple
    upper: tuple
    volume: Fraction

    @classmethod
    def from_vertices(cls, cell, vertices, budget):
        volume = budget.fraction(abs(_det(*vertices)) / 6)
        require(volume > 0, "SPACETIME_DEGENERATE_ELEMENT")
        faces, planes = [], []
        for opposite in range(4):
            face = tuple(point for i, point in enumerate(vertices) if i != opposite)
            a, b, c = face
            normal = _cross(_sub(b, a), _sub(c, a))
            if _dot(normal, _sub(vertices[opposite], a)) > 0:
                normal = tuple(-x for x in normal)
            faces.append(face)
            planes.append((normal, _dot(normal, a)))
        axes = list(zip(*vertices, strict=True))
        return cls(cell, tuple(vertices), tuple(faces), tuple(planes),
                   tuple(map(min, axes)), tuple(map(max, axes)), volume)


def _cap(points, normal):
    """Order the cutting face using an injective planar coordinate projection."""
    drop = next(i for i, coordinate in enumerate(normal) if coordinate)
    axes = [i for i in range(3) if i != drop]

    def project(point):
        return point[axes[0]], point[axes[1]]

    def boundary(sequence):
        chain = []
        for point in sequence:
            x, y = project(point)
            while len(chain) >= 2:
                x0, y0 = project(chain[-2])
                x1, y1 = project(chain[-1])
                if (x1 - x0) * (y - y0) > (y1 - y0) * (x - x0):
                    break
                chain.pop()
            chain.append(point)
        return chain

    ordered = sorted(points, key=project)
    return boundary(ordered)[:-1] + boundary(reversed(ordered))[:-1]


def _cut(faces, normal, offset, budget):
    points = {point for face in faces for point in face}
    distances = {point: budget.fraction(_dot(normal, point) - offset) for point in points}
    if min(distances.values()) >= 0:
        return []
    if max(distances.values()) <= 0:
        return faces
    cap = {point for point, distance in distances.items() if distance == 0}
    kept = []
    for face in faces:
        ring = []
        for i, b in enumerate(face):
            a = face[i - 1]
            da, db = distances[a], distances[b]
            if (da < 0 < db) or (db < 0 < da):
                ratio = da / (da - db)
                crossing = tuple(budget.fraction(x + (y - x) * ratio) for x, y in zip(a, b, strict=True))
                ring.append(crossing)
                cap.add(crossing)
            if db <= 0:
                ring.append(b)
        if len(ring) >= 3:
            kept.append(ring)
    cap_face = _cap(cap, normal)
    if len(cap_face) >= 3:
        kept.append(cap_face)
    return kept


def _intersection_faces(first, second, budget):
    if first.vertices == second.vertices:
        return first.faces
    faces = first.faces
    for normal, offset in second.planes:
        faces = _cut(faces, normal, offset, budget)
        if not faces:
            break
    return faces


def _volume(faces, budget):
    if not faces:
        return ZERO
    vertices = {p for face in faces for p in face}
    center = tuple(budget.fraction(sum(axis) / len(vertices)) for axis in zip(*vertices, strict=True))
    # The vertex centroid is interior for a full-dimensional convex body.
    # Each boundary triangle and the centroid form one nonoverlapping pyramid.
    volume = ZERO
    for face in faces:
        for j in range(1, len(face) - 1):
            volume = budget.fraction(volume + abs(_det(face[0], face[j], face[j + 1], center)) / 6)
    return volume


def intersection(first, second, budget):
    """Intersect two closed tetrahedra. Shared faces and edges have zero 3-volume."""
    faces = _intersection_faces(first, second, budget)
    return first.volume if faces is first.faces else _volume(faces, budget)


def _area_time_by_slab(regions, knots, budget):
    """Clip each convex region only to the slabs its time bounds touch."""
    budget.tick(len(knots))
    require(len(knots) >= 2 and all(left < right for left, right in zip(knots, knots[1:])),
            "SPACETIME_SLAB_CLOCK")
    result = [{} for _ in range(len(knots) - 1)]
    for key, faces in regions:
        budget.tick()
        if not faces:
            continue
        times = {point[2] for face in faces for point in face}
        first, last = min(times), max(times)
        require(knots[0] <= first <= last <= knots[-1], "SPACETIME_SLAB_WINDOW")
        for index in range(bisect_right(knots, first) - 1, bisect_left(knots, last)):
            budget.tick()
            start, end = knots[index:index + 2]
            region = faces
            if first < start:
                region = _cut(region, (0, 0, -1), -start, budget)
            if region and end < last:
                region = _cut(region, (0, 0, 1), end, budget)
            amount = _volume(region, budget)
            if amount:
                row = result[index]
                row[key] = budget.fraction(row.get(key, ZERO) + amount)
    return result


def measure_by_slab(elements, knots, budget):
    """Measure each cell against an increasing clock covering the partition."""
    return _area_time_by_slab(((element.cell, element.faces) for element in elements), knots, budget)


def overlap_by_slab(first, second, knots, budget):
    """Measure each donor-receiver intersection on the same supplied clock."""
    pairs = (((left.cell, right.cell), _intersection_faces(left, right, budget))
             for left, right in candidates(first, second, budget))
    return _area_time_by_slab(pairs, knots, budget)


def candidates(first, second, budget):
    """Sweep bounding boxes along the least occupied axis; yield each pair once."""
    internal = second is None
    groups = (first,) if internal else (first, second)
    all_elements = [element for group in groups for element in group]
    budget.tick(len(all_elements))

    def occupancy(axis):
        extent = max(e.upper[axis] for e in all_elements) - min(e.lower[axis] for e in all_elements)
        return sum(e.upper[axis] - e.lower[axis] for e in all_elements) / extent

    axis = min(range(3), key=occupancy)
    events = sorted((e.lower[axis], g, i) for g, group in enumerate(groups) for i, e in enumerate(group))
    active = [{} for _ in groups]
    exits = []
    for start, g, i in events:
        budget.tick()
        while exits and exits[0][0] <= start:
            _, previous, index = heappop(exits)
            del active[previous][index]
        current = groups[g][i]
        for other in active[g if internal else 1 - g].values():
            budget.tick()
            bounds = zip(current.lower, current.upper, other.lower, other.upper, strict=True)
            if all(a < d and c < b for a, b, c, d in bounds):
                yield (current, other) if g == 0 else (other, current)
        active[g][i] = current
        heappush(exits, (current.upper[axis], g, i))


def disjoint(elements, budget):
    for left, right in candidates(elements, None, budget):
        require(intersection(left, right, budget) == 0, "SPACETIME_OVERLAPPING_ELEMENTS")


def overlay(first, second, budget):
    """Both inputs must be internally disjoint. Check both coverage directions."""
    result = {}
    total = ZERO
    for left, right in candidates(first, second, budget):
        amount = intersection(left, right, budget)
        if amount:
            key = left.cell, right.cell
            result[key] = budget.fraction(result.get(key, ZERO) + amount)
            total = budget.fraction(total + amount)
    require(sum(e.volume for e in first) == total == sum(e.volume for e in second),
            "SPACETIME_DOMAIN_COVERAGE")
    return result
