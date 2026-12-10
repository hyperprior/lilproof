"""Tensor shapes with NumPy: a classifier proved to map every batch of images to one row of logits per image, and a mismatched layer caught."""

import numpy as np
from numpy.typing import NDArray

from lilproof import ProofError, check, fits, prove, theorem


@theorem
def same_padding_keeps_the_size(n: int, kernel: int) -> bool:
    if n < 1 or kernel < 1 or kernel % 2 == 0:
        return True
    return conv_output_size(n, kernel, 1, (kernel - 1) // 2) == n


@theorem
def stride_two_halves_an_even_size(n: int) -> bool:
    if n < 2 or n % 2 != 0:
        return True
    return conv_output_size(n, 3, 2, 1) == n // 2


@prove(same_padding_keeps_the_size)
@prove(stride_two_halves_an_even_size)
def conv_output_size(n: int, kernel: int, stride: int, padding: int) -> int:
    """The height (or width) a convolution produces."""
    return (n + 2 * padding - kernel) // stride + 1


@theorem
def a_row_bias_keeps_the_shape(x: NDArray[np.float64], bias: NDArray[np.float64]) -> bool:
    if x.ndim != 2 or bias.shape != (x.shape[1],) or not fits(x.shape):
        return True  # `fits`: a float64 array this size NumPy can make
    return add_bias(x, bias).shape == x.shape


@prove(a_row_bias_keeps_the_shape)
def add_bias(x: NDArray[np.float64], bias: NDArray[np.float64]) -> NDArray[np.float64]:
    return x + bias  # broadcast over the rows


@theorem
def one_row_of_logits_per_image(b: int, c: int, h: int, w: int, k: int) -> bool:
    if b <= 0 or c <= 0 or h <= 0 or w <= 0 or k <= 0:
        return True  # `reshape(b, -1)` raises for an empty batch
    if not (fits((b, c, h, w)) and fits((c * h * w, k)) and fits((k,)) and fits((b, k))):
        return True  # NumPy raises ValueError for arrays too large to make
    images = np.zeros((b, c, h, w))
    return logits(images, np.zeros((c * h * w, k)), np.zeros(k)).shape == (b, k)


@prove(one_row_of_logits_per_image)
def logits(
    images: NDArray[np.float64], weights: NDArray[np.float64], bias: NDArray[np.float64]
) -> NDArray[np.float64]:
    """A linear layer and a ReLU on flattened images: (batch, c, h, w) to (batch, k)."""
    flat = images.reshape(len(images), -1)
    return np.maximum(flat @ weights + bias, 0)


@theorem
def a_layer_sized_for_one_channel(b: int, c: int, h: int, w: int, k: int) -> bool:
    if b <= 0 or c < 0 or h <= 0 or w <= 0 or k <= 0:
        return True
    if not (fits((b, c, h, w)) and fits((h * w, k)) and fits((k,)) and fits((b, k))):
        return True
    images = np.zeros((b, c, h, w))
    return logits(images, np.zeros((h * w, k)), np.zeros(k)).shape == (b, k)


if __name__ == "__main__":
    print(logits(np.ones((2, 3, 4, 4)), np.ones((48, 10)), np.zeros(10)).shape)  # (2, 10)
    try:  # the weights forget the channels: `@` raises when c != 1
        check(prove(a_layer_sized_for_one_channel)(logits))
    except ProofError as e:
        print(e)  # false: a_layer_sized_for_one_channel(b=1, c=0, h=1, w=1, k=1) raises ValueError
