import math
from time import monotonic


def digit_sum(number, base):
    result = 0
    while number:
        number, digit = divmod(number, base)
        result += digit
    return result


def is_prime(value):
    return value >= 2 and all(value % d for d in range(2, math.isqrt(value) + 1))

started = monotonic()
checked = matches = 0
explicit = []
try:
    for m in range(2, 2001, 2):
        for b in range(3, m + 1, 2):
            checked += 1
            observed = is_prime(digit_sum(m * m, b))
            t = math.isqrt(b + 1)
            predicted = False
            if t % 2 == 0 and t * t == b + 1 and m % t == 0:
                quotient = m // t
                exponent = 0
                while quotient and quotient % b == 0:
                    quotient //= b
                    exponent += 1
                predicted = quotient == 1 and exponent > 0
            assert observed == predicted, (m, b, observed, predicted)
            if observed:
                matches += 1
                explicit.append((m, b))
    print(f'checked={checked} witnessed={matches} cases={explicit}')
    print('stopping reason: exhausted all admissible odd bases for positive even roots through 2000')
finally:
    print(f'elapsed={monotonic() - started:.3f}s')
