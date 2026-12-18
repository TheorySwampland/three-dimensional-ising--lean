module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Measurement

/-! Four real characters of a pair of commuting lattice mirrors.
The double-odd character carries a minus sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

abbrev Color := Fin 4

def orbit (s t : Site → Site) (x : Site) : Finset Site :=
  {x, s x, t x, s (t x)}

structure Fold where
  s : Site → Site
  t : Site → Site
  accept : Site → Prop
  inv_s : Function.Involutive s
  inv_t : Function.Involutive t
  comm : Function.Commute s t
  box_s : ∀ {R : ℕ} {x : Site}, x ∈ box R → s x ∈ box R
  box_t : ∀ {R : ℕ} {x : Site}, x ∈ box R → t x ∈ box R
  separate : ∀ {x y : Site}, accept x → accept y → x ≠ y →
    Disjoint (orbit s t x) (orbit s t y)

def channel (a b c d : ℝ) : Color → ℝ :=
  ![(a+b+c+d)/4, (a-b+c-d)/4, (a+b-c-d)/4, (-a+b+c-d)/4]

def Y (f : Fold) (R : ℕ) (x : Site) (i : Color) (σ : BoxConfig R) : ℝ :=
  let s := localSpin .free σ
  channel (s x) (s (f.s x)) (s (f.t x)) (s (f.s (f.t x))) i

def Valid (f : Fold) (R : ℕ) (x : Site) : Prop := f.accept x ∧ x ∈ box R

def J (h : ℕ) (x : Site) (σ : SpinConfiguration) : ℝ :=
  if h = 0 then bondDifference σ x
  else spinValue σ (x + Pi.single 0 (h : ℤ)) * spinValue σ (x - Pi.single 0 (h : ℤ)) -
    spinValue σ (x + Pi.single 1 (h : ℤ)) * spinValue σ (x - Pi.single 1 (h : ℤ))

end StressTensor.Route
end
