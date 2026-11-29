"""Compare LT's finite endpoint product to published diagonal metrics on whole rods."""
import sympy as sp


def native(axes, nodes, rod, k):
    """Multiply the actual endpoint matrices in the common Killing basis."""
    def endpoint(collapsing, node):
        entries = [-1, -1, -1]
        entries[collapsing] = 2 * (k - node)
        return sp.diag(*entries)

    left = sp.eye(3)
    right = sp.eye(3)
    for j, node in enumerate(nodes):
        transfer = endpoint(axes[j], node).inv() * endpoint(axes[j + 1], node)
        if j < rod:
            left = transfer.inv() * left
        else:
            right = right * transfer
    return -left * sp.diag(-1, 1, -1) * right.T


def tangherlini(t, poles):
    lower, upper = poles
    return [-lower / upper, upper, t / lower]


def emparan_reall_static(t, poles):
    # Increasing order in the published solution is a_3, a_2, a_1.
    horizon_start, horizon_end, outer_corner = poles
    return [
        -horizon_start / horizon_end,
        outer_corner,
        t * horizon_end / (horizon_start * outer_corner),
    ]


def check(axes, metric):
    nodes = sp.symbols(f'c0:{len(axes) - 1}', real=True)
    k, t = sp.symbols('k t', real=True)
    for rod, collapsing in enumerate(axes):
        # For each explicit monomial only the first nonvanishing term is needed.
        # m_j=t/(sqrt(t+(k-c_j)^2)+k-c_j) to the right of the j-th endpoint.
        poles = [
            t / (2 * (k - node)) if j < rod else 2 * (node - k)
            for j, node in enumerate(nodes)
        ]
        diagonal = metric(t, poles)
        surviving = [i for i in range(3) if i != collapsing]
        block_det = sp.cancel(diagonal[surviving[0]] * diagonal[surviving[1]])
        expected = [-value for value in diagonal]
        expected[collapsing] = -1 / block_det
        assert all(t not in sp.cancel(value).free_symbols for value in expected)
        actual = native(axes, nodes, rod, k)
        assert all(sp.cancel(a) == 0 for a in actual - sp.diag(*expected))
    print(f'PASS: {metric.__name__}, all {len(axes)} open rods')


if __name__ == '__main__':
    check([2, 0, 1], tangherlini)
    check([2, 0, 2, 1], emparan_reall_static)
