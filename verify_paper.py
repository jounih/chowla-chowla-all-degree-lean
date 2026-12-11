"""Independent contour quadrature at t=1. Requires mpmath."""
import mpmath as mp

mp.mp.dps = 62
tol = mp.mpf("1e-20")


def check(label, x, y):
    error = abs(x - y)
    print(f"{label}: {mp.nstr(error, 5)}", flush=True)
    if not error < tol:
        raise ArithmeticError(label)


def incident_pair(d, saddle):
    """Two exact roots of Im P=0 on the negative real P-ray."""
    r = d - 1
    limit = mp.pi/d

    def integrand(theta):
        if theta >= limit:
            return 0
        if theta == 0:
            rho, slope = 1, 0
        else:
            rho = (d*mp.sin(theta)/mp.sin(d*theta))**(mp.mpf(1)/r)
            slope = rho*(mp.cot(theta)-d*mp.cot(d*theta))/r
        upper = rho*mp.expj(theta)
        derivative = (slope+1j*rho)*mp.expj(theta)
        phase = upper**d - d*upper
        weight = mp.exp(-saddle**d*phase.real)
        return saddle*(derivative.conjugate()-derivative)*weight

    # Stop inside the sector: beyond this the physical exponential is
    # negligible, and sin(d*theta) tends to zero at its boundary.
    return mp.quad(integrand, [0, limit/2, 9*limit/10, limit*9999/10000])


def contours(d, k=None):
    """Oriented valley integrals through saddle vertices. k=None sums k>=1."""
    r = d - 1
    count = d // 2 if d % 2 == 0 else (d + 1) // 4
    total = 0
    for j in range(count):
        angle = (4*j + 1)*mp.pi/(2*r)
        unit = (2*mp.pi/d)**(mp.mpf(1)/r)*mp.expj(angle)
        saddle = unit*(k or 1)**(mp.mpf(1)/r)
        if k:
            action = saddle**d - 2j*mp.pi*k*saddle
            check(f"d={d} saddle {j}, k={k} rate", action,
                  -r*unit**d*k**(mp.mpf(d)/r))

        def arm(index):
            direction = mp.expj(2*mp.pi*index/d)

            def integrand(x):
                z = saddle + direction*x
                frequency = (mp.expj(2*mp.pi*k*z) if k else
                             1/mp.expm1(-2j*mp.pi*z))
                return direction*mp.exp(-z**d)*frequency
            return mp.quad(integrand, [0, 1, 2, 4, 8])

        increment = arm(j) - arm(j+1)
        if k:
            check(f"d={d} oriented saddle {j}, k={k}", increment,
                  incident_pair(d, saddle))
        total += increment
    if d % 2:
        direction = mp.expj(2*mp.pi*count/d)

        def endpoint(x):
            if x == 0:
                return 0
            z = direction*x
            frequency = (mp.expj(2*mp.pi*k*z) if k else
                         1/mp.expm1(-2j*mp.pi*z))
            # The subtracted integral at each frequency is purely imaginary.
            return 2*(direction*mp.expm1(-x**d)*frequency).real
        total = 2*total.real + mp.quad(endpoint, [0, 1, 2, 4, 8, 16, 32])
    return total


for degree in (3, 4, 5, 6):
    for mode in (1, 2):
        real_line = 2*mp.quad(lambda x: mp.exp(-x**degree)*mp.cos(2*mp.pi*mode*x),
                              [0, 1, 2, 4, 8])
        check(f"d={degree} Fourier mode {mode}", contours(degree, mode), real_line)
    lattice = sum(mp.exp(-n**degree) for n in range(10))
    check(f"d={degree} Poisson sum", contours(degree),
          lattice - mp.mpf("0.5") - mp.gamma(1 + mp.mpf(1)/degree))

# Odd endpoint normalization at a second physical parameter. Use Im(g-i*g^d)=0
# to parametrize g, and integrate J(v) dv = dg along the inverse branch.
def check_endpoint(d):
    r = d - 1
    p = mp.mpf("1.25")
    b = 4*mp.pi
    c = b**(mp.mpf(1)/r)
    limit = mp.pi/(2*d)
    direction = mp.expj(2*mp.pi*((d+1)//4)/d)

    def inverse_path(a):
        if a == 0:
            return 0
        theta = limit*a**r
        rho = (mp.sin(theta)/mp.cos(d*theta))**(mp.mpf(1)/r)
        g = rho*mp.expj(theta)
        slope = (mp.cot(theta) + d*mp.tan(d*theta))/r
        dg = g*(slope+1j)*limit*r*a**(r-1)
        if d % 4 == 1:
            dg = dg.conjugate()
        v = (g-1j*g**d).real
        return 2*(1j*p*c*dg).real*mp.exp(-p*c**d*v)

    inverse = mp.quad(inverse_path, [0, mp.mpf(".5"), mp.mpf(".9"), mp.mpf(".9999")])
    valley = mp.quad(lambda x: 2*(direction*mp.exp(-x**d/p**r+1j*b*direction*x)).real,
                     [0, 1, 2, 4, 8])
    check(f"d={d} paired endpoint at p={p}, k=2", inverse, valley)


for degree in (3, 5):
    check_endpoint(degree)

# Complete the square in the Gaussian phase at z=i*pi*k.
for mode in (1, 2, 3, 5, 7):
    z = 1j*mp.pi*mode
    check(f"d=2 rate / pi^2, k={mode}", (z*z-2j*mp.pi*mode*z)/mp.pi**2, mode**2)
