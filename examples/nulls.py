"""Missing values. An `int | None` used as an int raises TypeError on None, so
a theorem must show the code checks for None first."""

from lilproof import ProofError, check, implies, prove, theorem


@theorem
def is_valid(age: int | None) -> bool:
    return 0 <= clean_age(age) <= 120


@theorem
def keeps_plausible_ages(age: int | None) -> bool:
    return implies(age is not None and 0 <= age <= 120, clean_age(age) == age)


@prove(is_valid)
@prove(keeps_plausible_ages)
def clean_age(age: int | None) -> int:
    if age is None:
        return 0
    return max(0, min(age, 120))


def years_to_retirement(age: int | None) -> int:
    return 67 - age  # forgot the None check


@theorem
def not_retired_yet(age: int | None) -> bool:
    return years_to_retirement(age) <= 67 or True


if __name__ == "__main__":
    print(clean_age(None), clean_age(200))  # 0 120
    try:
        check(prove(not_retired_yet)(years_to_retirement), not_retired_yet)
    except ProofError as e:
        print(e)  # ... not_retired_yet(age=None) raises TypeError
