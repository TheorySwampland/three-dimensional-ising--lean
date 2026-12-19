module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! Integer axial targets in the order longitudinal, two tilts,
transverse diagonal and transverse shear. The two coordinates of a
trace-free transverse block have squared length two. -/

@[expose] public section
namespace StressTensor.IsingIII.TTT.Wick

/-- Six times the reflected Gram matrix on the five axial tests. -/
def target2 (i j : Fin 5) : ℤ :=
  if i = j then ![9, -12, -12, 12, 12] i else 0

/-- Integer coordinates of the five unit basis tests. -/
def axisCoord (i r : Fin 5) : ℤ := if i = r then 1 else 0

def axisDot (i j : Fin 5) : ℤ :=
  axisCoord i 1 * axisCoord j 1 + axisCoord i 2 * axisCoord j 2

def axisBlock (i j : Fin 5) : ℤ :=
  axisCoord i 3 * axisCoord j 3 + axisCoord i 4 * axisCoord j 4

def axisSandwich (i j k : Fin 5) : ℤ :=
  axisCoord i 3 * (axisCoord j 1 * axisCoord k 1 - axisCoord j 2 * axisCoord k 2) +
    axisCoord i 4 * (axisCoord j 1 * axisCoord k 2 + axisCoord j 2 * axisCoord k 1)

/-- Integer form with the longitudinal and transverse readings as its
arguments. The mixed coefficient is integral when nine divides 4p − 6q. -/
def target3 (p q : ℤ) (i j k : Fin 5) : ℤ :=
  p * axisCoord i 0 * axisCoord j 0 * axisCoord k 0 +
    (-4 * q) * (axisCoord i 0 * axisDot j k + axisCoord j 0 * axisDot k i +
      axisCoord k 0 * axisDot i j) +
    q * (axisCoord i 0 * axisBlock j k + axisCoord j 0 * axisBlock k i +
      axisCoord k 0 * axisBlock i j) +
    ((4 * p - 6 * q) / 9) *
      (axisSandwich i j k + axisSandwich j k i + axisSandwich k i j)

end StressTensor.IsingIII.TTT.Wick
end
