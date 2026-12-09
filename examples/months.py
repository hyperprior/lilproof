"""Branches, early returns, `%` and helpers. `is_leap` returns `bool`, so it
becomes a Lean `def` returning `Bool`; `days_in_month` becomes one returning `Int`."""

from lilproof import implies, prove, theorem


def is_leap(year: int) -> bool:
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


@theorem
def is_a_real_month_length(year: int, month: int) -> bool:
    return implies(1 <= month <= 12, 28 <= days_in_month(year, month) <= 31)


@theorem
def february_follows_leap_years(year: int) -> bool:
    leap = is_leap(year)
    return implies(leap, days_in_month(year, 2) == 29) and implies(
        not leap, days_in_month(year, 2) == 28
    )


@theorem
def thirty_days_hath_september(year: int) -> bool:
    return (
        days_in_month(year, 9) == 30
        and days_in_month(year, 4) == 30
        and days_in_month(year, 6) == 30
        and days_in_month(year, 11) == 30
    )


@prove(is_a_real_month_length)
@prove(february_follows_leap_years)
@prove(thirty_days_hath_september)
def days_in_month(year: int, month: int) -> int:
    if month == 2:
        if is_leap(year):
            return 29
        return 28
    if month == 4 or month == 6 or month == 9 or month == 11:
        return 30
    return 31


if __name__ == "__main__":
    print([days_in_month(2024, m) for m in range(1, 13)])
