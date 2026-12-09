"""An ML pipeline on the iris data, proved step by step: parse CSV lines into flowers
with exact `Fraction` measurements, fit a nearest-centroid classifier (one mean point
per species), predict, and measure accuracy. Only reading the file is unproved.

Run it to train on two thirds of `data/iris.csv` and report accuracy on the rest.
"""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from lilproof import prove, requires, theorem

# Parsing: "5.1" -> Fraction(51, 10), exactly. Malformed text raises ValueError (from
# `requires`, at runtime), so the theorems may assume well-formed input.


def is_decimal(s: str) -> bool:
    return (
        len(s) > 0
        and s != "."
        and all(c == "." or "0" <= c <= "9" for c in s)
        and [c for c in s].count(".") <= 1
    )


def digit(c: str) -> int:
    """The value of a digit character: how many digits come before it."""
    return len([d for d in "0123456789" if d < c])


@theorem
def parsed_decimals_are_non_negative(s: str) -> bool:
    if not is_decimal(s):
        return True
    return parse_decimal(s) >= 0


@theorem
def parses_iris_measurements() -> bool:
    return (
        parse_decimal("5.1") == Fraction(51, 10)
        and parse_decimal(".2") == Fraction(1, 5)
        and parse_decimal("3") == 3
    )


@requires(is_decimal)
@prove(parsed_decimals_are_non_negative)
@prove(parses_iris_measurements, tactic="decide +kernel")
def parse_decimal(s: str) -> Fraction:
    value = 0
    scale = 1
    seen_point = False
    for c in s:
        if c == ".":
            seen_point = True
        else:
            value = value * 10 + digit(c)
            if seen_point:
                scale = scale * 10
        assert value >= 0 and scale >= 1
    return Fraction(value, scale)


# Rows: `5.1,3.5,1.4,.2,"Setosa"` -> Flower(...).


@dataclass(frozen=True)
class Flower:
    sepal_length: Fraction
    sepal_width: Fraction
    petal_length: Fraction
    petal_width: Fraction
    species: str


def species() -> list[str]:
    return ["Setosa", "Versicolor", "Virginica"]


def is_row(line: str) -> bool:
    fields = line.split(",")
    return (
        len(fields) == 5
        and is_decimal(fields[0])
        and is_decimal(fields[1])
        and is_decimal(fields[2])
        and is_decimal(fields[3])
        and fields[4].strip('"') in species()
    )


@theorem
def rows_have_a_known_species_and_no_negative_measurement(line: str) -> bool:
    if not is_row(line):
        return True
    f = parse_row(line)
    return (
        f.species in species()
        and f.sepal_length >= 0
        and f.sepal_width >= 0
        and f.petal_length >= 0
        and f.petal_width >= 0
    )


@requires(is_row)
@prove(rows_have_a_known_species_and_no_negative_measurement)
def parse_row(line: str) -> Flower:
    fields = line.split(",")
    return Flower(
        parse_decimal(fields[0]),
        parse_decimal(fields[1]),
        parse_decimal(fields[2]),
        parse_decimal(fields[3]),
        fields[4].strip('"'),
    )


# Features and distances: a flower as a point; squared Euclidean distance, exact.


@dataclass(frozen=True)
class Point:
    sepal_length: Fraction
    sepal_width: Fraction
    petal_length: Fraction
    petal_width: Fraction


def features(f: Flower) -> Point:
    return Point(f.sepal_length, f.sepal_width, f.petal_length, f.petal_width)


@theorem
def distances_are_non_negative(a: Point, b: Point) -> bool:
    return distance(a, b) >= 0


@theorem
def distance_is_symmetric(a: Point, b: Point) -> bool:
    return distance(a, b) == distance(b, a)


@theorem
def a_point_is_at_distance_zero_from_itself(a: Point) -> bool:
    return distance(a, a) == 0


@prove(distances_are_non_negative)
@prove(distance_is_symmetric)
@prove(a_point_is_at_distance_zero_from_itself)
def distance(a: Point, b: Point) -> Fraction:
    return (
        (a.sepal_length - b.sepal_length) ** 2
        + (a.sepal_width - b.sepal_width) ** 2
        + (a.petal_length - b.petal_length) ** 2
        + (a.petal_width - b.petal_width) ** 2
    )


# The model: one centroid (mean point) per species; a prediction is the species of
# the nearest centroid.


@dataclass(frozen=True)
class Centroid:
    species: str
    center: Point


@theorem
def the_nearest_centroid_is_in_the_model(x: Point, model: list[Centroid]) -> bool:
    if len(model) == 0:
        return True
    return nearest_centroid(x, model) in model


@theorem
def no_centroid_is_nearer(x: Point, model: list[Centroid]) -> bool:
    if len(model) == 0:
        return True
    best = distance(x, nearest_centroid(x, model).center)
    return all(best <= distance(x, c.center) for c in model)


@prove(the_nearest_centroid_is_in_the_model)
@prove(no_centroid_is_nearer)
def nearest_centroid(x: Point, model: list[Centroid]) -> Centroid:
    distances = [distance(x, c.center) for c in model]
    return model[distances.index(min(distances))]


@theorem
def predicts_a_species_it_was_trained_on(x: Point, model: list[Centroid]) -> bool:
    if len(model) == 0:
        return True
    return predict(x, model) in [c.species for c in model]


@prove(predicts_a_species_it_was_trained_on)
def predict(x: Point, model: list[Centroid]) -> str:
    return nearest_centroid(x, model).species


# Training: the centroid of each species is the mean of its flowers' points.


def members(flowers: list[Flower], s: str) -> list[Point]:
    return [features(f) for f in flowers if f.species == s]


@theorem
def an_average_is_between_the_extremes(values: list[Fraction]) -> bool:
    if len(values) == 0:
        return True
    return min(values) <= average(values) <= max(values)


@prove(an_average_is_between_the_extremes)
def average(values: list[Fraction]) -> Fraction:
    return sum(values, Fraction(0)) / len(values)  # ZeroDivisionError for no values


@theorem
def a_centroid_is_within_its_points(points: list[Point]) -> bool:
    """Each coordinate of a mean lies between the smallest and largest of its points'."""
    if len(points) == 0:
        return True
    c = mean(points)
    return (
        min(p.sepal_length for p in points) <= c.sepal_length <= max(p.sepal_length for p in points)
        and min(p.sepal_width for p in points)
        <= c.sepal_width
        <= max(p.sepal_width for p in points)
        and min(p.petal_length for p in points)
        <= c.petal_length
        <= max(p.petal_length for p in points)
        and min(p.petal_width for p in points)
        <= c.petal_width
        <= max(p.petal_width for p in points)
    )


@prove(a_centroid_is_within_its_points, using=[an_average_is_between_the_extremes])
def mean(points: list[Point]) -> Point:
    """The centroid: each coordinate averaged (`fit` never passes no points)."""
    return Point(
        average([p.sepal_length for p in points]),
        average([p.sepal_width for p in points]),
        average([p.petal_length for p in points]),
        average([p.petal_width for p in points]),
    )


@theorem
def a_centroid_of_some_points_never_raises(points: list[Point]) -> bool:
    if len(points) == 0:
        return True
    return mean(points) == mean(points)  # evaluating it raises nothing


@theorem
def fits_at_most_one_centroid_per_known_species(flowers: list[Flower]) -> bool:
    model = fit(flowers)
    return len(model) <= len(species()) and all(c.species in species() for c in model)


@prove(fits_at_most_one_centroid_per_known_species, using=[a_centroid_of_some_points_never_raises])
def fit(flowers: list[Flower]) -> list[Centroid]:
    """A centroid for each known species with any flowers."""
    return [
        Centroid(s, mean(members(flowers, s))) for s in species() if len(members(flowers, s)) > 0
    ]


# Evaluation: a deterministic split (every third flower held out), and accuracy.


@theorem
def the_split_holds_only_flower_indices(n: int) -> bool:
    train, test = split(n)
    return all(0 <= i < n for i in train + test)


@theorem
def every_flower_is_on_exactly_one_side(n: int) -> bool:
    train, test = split(n)
    return all((i in train) != (i in test) for i in range(n))


@prove(the_split_holds_only_flower_indices)
@prove(every_flower_is_on_exactly_one_side)
def split(n: int) -> tuple[list[int], list[int]]:
    """Indices of the training and the test flowers among `n`."""
    return [i for i in range(n) if i % 3 != 0], [i for i in range(n) if i % 3 == 0]


@theorem
def accuracy_is_a_fraction_of_the_test_set(model: list[Centroid], test: list[Flower]) -> bool:
    if len(model) == 0 or len(test) == 0:
        return True
    return 0 <= accuracy(model, test) <= 1


@prove(accuracy_is_a_fraction_of_the_test_set)
def accuracy(model: list[Centroid], test: list[Flower]) -> Fraction:
    correct = [f for f in test if predict(features(f), model) == f.species]
    return Fraction(len(correct), len(test))


def load(path: Path) -> list[Flower]:
    """Read the CSV (unproved: file I/O), skipping the header line."""
    return [parse_row(line) for line in path.read_text().splitlines()[1:]]


if __name__ == "__main__":
    flowers = load(Path(__file__).parent / "data" / "iris.csv")
    train_at, test_at = split(len(flowers))
    model = fit([flowers[i] for i in train_at])
    test = [flowers[i] for i in test_at]
    for c in model:
        print(c.species, {k: float(v) for k, v in vars(c.center).items()})
    print(f"accuracy on {len(test)} held-out flowers: {float(accuracy(model, test)):.3f}")
