"""Validated input with pydantic: a model's field constraints hold in every proof about it, and building one is proved never to fail."""

from fractions import Fraction
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

from lilproof import ProofError, check, prove, requires, theorem


class Response(BaseModel):
    """One survey answer. pydantic raises ValidationError for anything else, so
    proofs about a Response may assume the constraints."""

    model_config = ConfigDict(frozen=True, strict=True)
    rating: int = Field(ge=0, le=10)
    channel: Literal["email", "web"]
    comment: str = Field(max_length=280)


class Summary(BaseModel):
    """What a batch of responses reports. Building one validates it too."""

    model_config = ConfigDict(frozen=True, strict=True)
    responses: int = Field(ge=1)
    mean_rating: Fraction = Field(ge=0, le=10)


@theorem
def a_percentage_is_between_0_and_100(r: Response) -> bool:
    return 0 <= percentage(r) <= 100  # true because 0 <= rating <= 10


@prove(a_percentage_is_between_0_and_100)
def percentage(r: Response) -> int:
    return r.rating * 10


@theorem
def promoters_rate_9_or_10(r: Response) -> bool:
    return implies_promoter(r) == (r.rating in [9, 10])


@prove(promoters_rate_9_or_10)
def implies_promoter(r: Response) -> bool:
    return r.rating >= 9


@theorem
def ratings_add_up_to_at_most_10_each(rs: list[Response]) -> bool:
    return 0 <= total_rating(rs) <= 10 * len(rs)


@prove(ratings_add_up_to_at_most_10_each)
def total_rating(rs: list[Response]) -> int:
    return sum(r.rating for r in rs)


def has_responses(rs: list[Response]) -> bool:
    return len(rs) > 0


@theorem
def summarizing_never_fails_validation(rs: list[Response]) -> bool:
    if not has_responses(rs):
        return True
    return summarize(rs).responses == len(rs)


@prove(summarizing_never_fails_validation, using=[ratings_add_up_to_at_most_10_each])
@requires(has_responses)
def summarize(rs: list[Response]) -> Summary:
    """The mean of ratings in [0, 10] is in [0, 10]: `Summary(...)` never raises."""
    return Summary(responses=len(rs), mean_rating=Fraction(total_rating(rs), len(rs)))


@theorem
def summarizing_an_empty_batch_fails(rs: list[Response]) -> bool:
    return summarize_unguarded(rs).responses == len(rs)


def summarize_unguarded(rs: list[Response]) -> Summary:
    return Summary(responses=len(rs), mean_rating=Fraction(total_rating(rs), max(len(rs), 1)))


if __name__ == "__main__":
    batch = [
        Response(rating=9, channel="web", comment="great"),
        Response(rating=6, channel="email", comment=""),
    ]
    print(summarize(batch))  # responses=2 mean_rating=Fraction(15, 2)
    try:  # `responses` must be at least 1: an empty batch fails validation
        check(prove(summarizing_an_empty_batch_fails)(summarize_unguarded))
    except ProofError as e:
        print(e)  # false: summarizing_an_empty_batch_fails(rs=[]) raises ValidationError
