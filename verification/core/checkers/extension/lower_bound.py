#!/usr/bin/env python3
"""Exact four-point Gram-matrix checker for the model four-fold lower bound.

The program uses only the Python standard library and exact rational arithmetic.  It has no
assert statements, and its output is deterministic under both normal and optimized Python.
Items [LB], [NC3], and [NCX] check the four-point unique-Gram argument and its two controls.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations_with_replacement
import sys


RESULTS = []


def check(tag, text, condition):
    ok = bool(condition)
    RESULTS.append(ok)
    print("[%s] %s  %s" % ("PASS" if ok else "FAIL", tag, text))
    return ok


def rank(rows, columns):
    matrix = [[Fraction(value) for value in row] for row in rows if any(row)]
    pivot = 0
    for column in range(columns):
        chosen = None
        for row in range(pivot, len(matrix)):
            if matrix[row][column] != 0:
                chosen = row
                break
        if chosen is None:
            continue
        matrix[pivot], matrix[chosen] = matrix[chosen], matrix[pivot]
        pivot_value = matrix[pivot][column]
        matrix[pivot] = [value / pivot_value for value in matrix[pivot]]
        for row in range(len(matrix)):
            if row != pivot and matrix[row][column] != 0:
                factor = matrix[row][column]
                matrix[row] = [a - factor * b for a, b in zip(matrix[row], matrix[pivot])]
        pivot += 1
        if pivot == len(matrix):
            break
    return pivot


def nullspace(rows, columns):
    matrix = [[Fraction(value) for value in row] for row in rows]
    pivot_columns = []
    pivot = 0
    for column in range(columns):
        chosen = None
        for row in range(pivot, len(matrix)):
            if matrix[row][column] != 0:
                chosen = row
                break
        if chosen is None:
            continue
        matrix[pivot], matrix[chosen] = matrix[chosen], matrix[pivot]
        pivot_value = matrix[pivot][column]
        matrix[pivot] = [value / pivot_value for value in matrix[pivot]]
        for row in range(len(matrix)):
            if row != pivot and matrix[row][column] != 0:
                factor = matrix[row][column]
                matrix[row] = [a - factor * b for a, b in zip(matrix[row], matrix[pivot])]
        pivot_columns.append(column)
        pivot += 1
        if pivot == len(matrix):
            break
    free_columns = [column for column in range(columns) if column not in pivot_columns]
    basis = []
    for free in free_columns:
        vector = [0] * columns
        vector[free] = 1
        for row, column in enumerate(pivot_columns):
            vector[column] = -matrix[row][free]
        basis.append(vector)
    return basis


X1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
Y1 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
X2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
Y2 = []
for first, second in combinations_with_replacement(range(4), 2):
    exponents = [0, 0, 0, 0]
    exponents[first] += 1
    exponents[second] += 1
    Y2.append(tuple(exponents))
R1_MONOMIALS = [(x, y) for x in X1 for y in Y1]
R1_BASIS = [monomial for monomial in R1_MONOMIALS if monomial != ((0, 0, 1), (0, 0, 1, 0))]
R2_MONOMIALS = [(x, y) for x in X2 for y in Y2]
R1_INDEX = {monomial: index for index, monomial in enumerate(R1_BASIS)}
R2_INDEX = {monomial: index for index, monomial in enumerate(R2_MONOMIALS)}


def add_exponents(left, right):
    return tuple(a + b for a, b in zip(left, right))


def bilinear_product(left, right):
    output = [0] * len(R2_MONOMIALS)
    for left_index, left_value in enumerate(left):
        if left_value == 0:
            continue
        left_x, left_y = R1_BASIS[left_index]
        for right_index, right_value in enumerate(right):
            if right_value == 0:
                continue
            right_x, right_y = R1_BASIS[right_index]
            monomial = (add_exponents(left_x, right_x), add_exponents(left_y, right_y))
            output[R2_INDEX[monomial]] += left_value * right_value
    return output


def relation_product(monomial):
    output = [0] * len(R2_MONOMIALS)
    x, y = monomial
    for index in range(3):
        relation_x = X1[index]
        relation_y = Y1[index]
        target = (add_exponents(relation_x, x), add_exponents(relation_y, y))
        output[R2_INDEX[target]] += 1
    return output


IDEAL = [relation_product(monomial) for monomial in R1_MONOMIALS]


def point_evaluation(point):
    x = point[:3]
    y = point[3:]
    return [sum(x[i] * y[j] for i in range(3) for j in range(4) if (X1[i], Y1[j]) == monomial) for monomial in R1_BASIS]


def point_on_x(point):
    return sum(point[i] * point[3 + i] for i in range(3)) == 0


def vanishing_space(points):
    return nullspace([point_evaluation(point) for point in points], len(R1_BASIS))


def gram_rank(points):
    vanishing = vanishing_space(points)
    products = [bilinear_product(left, right) for left, right in combinations_with_replacement(vanishing, 2)]
    quotient_rank = rank(IDEAL + products, len(R2_MONOMIALS)) - rank(IDEAL, len(R2_MONOMIALS))
    return len(vanishing), len(products), quotient_rank


def main():
    points = [
        [1, 0, 0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 1, 0],
        [0, 0, 1, 1, 0, 0, 0],
        [1, 1, 1, 1, -1, 0, 1],
    ]
    on_x = all(point_on_x(point) for point in points)
    dimension, product_count, product_rank = gram_rank(points)
    check("LB", "four explicit real points lie on X", on_x)
    check("LB", "their vanishing space has dimension 7", dimension == 7)
    check("LB", "Sym^2 W has 28 generators and rank 28 in R_2", product_count == 28 and product_rank == 28)
    check("LB", "the four-point Gram map is injective, so the identity Gram matrix has rank 7", product_rank == product_count)

    three_points = points[:3]
    dimension_3, product_count_3, product_rank_3 = gram_rank(three_points)
    check("NC3", "three points give dim W = 8 and a nontrivial Gram kernel", dimension_3 == 8 and product_count_3 == 36 and product_rank_3 < product_count_3)

    common_x_points = [
        [1, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 1, 0, 2],
        [1, 0, 0, 0, 0, 1, 3],
        [1, 0, 0, 0, 1, 1, 4],
    ]
    common_dimension, common_products, common_rank = gram_rank(common_x_points)
    common_x = len({tuple(point[:3]) for point in common_x_points}) == 1
    check("NCX", "four points with a common x lie on X", common_x and all(point_on_x(point) for point in common_x_points))
    check("NCX", "the common-x control has dim W = 8 and a nontrivial Gram kernel", common_dimension == 8 and common_products == 36 and common_rank < common_products)

    passed = sum(1 for result in RESULTS if result)
    print("RESULT: %s (%d checks, %d failed)" % ("PASS" if all(RESULTS) else "FAIL", len(RESULTS), len(RESULTS) - passed))
    return 0 if RESULTS and all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
