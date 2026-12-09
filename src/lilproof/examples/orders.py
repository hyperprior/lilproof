"""Rows as records: a frozen dataclass becomes a Lean `structure`, so a theorem
can talk about whole rows."""

from dataclasses import dataclass

from lilproof import implies, prove, theorem


@dataclass(frozen=True)
class Order:
    quantity: int
    unit_price: int  # cents
    coupon: int | None  # cents off, if any


@dataclass(frozen=True)
class Line:
    order: Order
    total: int


def is_sane(o: Order) -> bool:
    return o.quantity >= 0 and o.unit_price >= 0


@theorem
def never_negative(o: Order) -> bool:
    return implies(is_sane(o), price(o).total >= 0)


@theorem
def keeps_the_order(o: Order) -> bool:
    return price(o).order == o


@theorem
def coupons_only_lower_the_price(o: Order) -> bool:
    plain = Order(o.quantity, o.unit_price, coupon=None)
    return implies(is_sane(o), price(o).total <= price(plain).total)


@prove(never_negative)
@prove(keeps_the_order)
@prove(coupons_only_lower_the_price)
def price(o: Order) -> Line:
    total = o.quantity * o.unit_price
    if o.coupon is not None:
        total = max(0, total - max(0, o.coupon))
    return Line(o, total)


@theorem
def sane_orders_never_owe_negative(orders: list[Order]) -> bool:
    return implies(all(is_sane(o) for o in orders), total_due(orders) >= 0)


@prove(sane_orders_never_owe_negative)
def total_due(orders: list[Order]) -> int:
    return sum(price(o).total for o in orders)


if __name__ == "__main__":
    print(price(Order(3, 250, coupon=100)))  # Line(order=Order(...), total=650)
    print(total_due([Order(3, 250, coupon=100), Order(1, 99, coupon=None)]))  # 749
