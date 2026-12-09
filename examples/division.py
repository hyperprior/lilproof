"""Division by a variable. `a // b` raises when `b` is 0, so a theorem that may
divide by zero must also show it never does. The first theorem guards the
division the way calling code would; the second is false at `b == 0`."""

from lilproof import ProofError, check, prove, theorem


def per_item(total: int, count: int) -> int:
    return total // count


@theorem
def never_more_than_the_total(total: int, count: int) -> bool:
    # `or` short-circuits, so `per_item` runs only when `count > 0`.
    return not (total >= 0 and count > 0) or per_item(total, count) <= total


@theorem
def unguarded(total: int, count: int) -> bool:
    return per_item(total, count) * count <= total


prove(never_more_than_the_total)(per_item)  # `lilproof check examples` proves it

if __name__ == "__main__":
    print(per_item(10, 3))  # 3
    try:
        check(prove(unguarded)(per_item), unguarded)
    except ProofError as e:
        print(e)  # ... unguarded(total=0, count=0) raises ZeroDivisionError
