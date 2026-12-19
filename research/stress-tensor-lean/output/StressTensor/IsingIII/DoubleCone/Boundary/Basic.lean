module

public import StressTensor.IsingIII.DoubleCone.Basic

/-! Parameters for the distributional boundary comparison. The two
real parameters are height and homotopy time. The remaining variables
are integrated against a compactly supported amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

abbrev Param (n : ℕ) := ℝ × ℝ × Config 2 n
abbrev Index (n : ℕ) := Fin n × Fin 3

variable {n : ℕ}

def radial : Param n := (1, 0, 0)
def slide : Param n := (0, 1, 0)
def axis (i : Index n) : Config 2 n := Pi.single i.1 (Pi.single i.2 1)
def along (i : Index n) : Param n := (0, 0, axis i)

def box (K : Set (Config 2 n)) (b : ℝ) : Set (Param n) :=
  Icc 0 b ×ˢ Icc 0 1 ×ˢ K

def interiorBox (K : Set (Config 2 n)) (b : ℝ) : Set (Param n) :=
  Ioc 0 b ×ˢ Icc 0 1 ×ˢ K

theorem box_compact {K : Set (Config 2 n)} (hK : IsCompact K) (b : ℝ) :
    IsCompact (box K b) := isCompact_Icc.prod (isCompact_Icc.prod hK)

theorem interior_subset (K : Set (Config 2 n)) (b : ℝ) : interiorBox K b ⊆ box K b :=
  fun _ hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩

/-- Smoothness through height zero, uniformly localized by the same compact set. -/
def Regular (K : Set (Config 2 n)) (b : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Param n → E) : Prop :=
  ∀ p ∈ box K b, ContDiffAt ℝ ∞ f p

structure Amplitude (K : Set (Config 2 n)) (b : ℝ) where
  val : Param n → ℂ
  smooth : Regular K b val
  support : ∀ p, p.2.2 ∉ K → val p = 0

/-- A parameter derivative expressed in the complex span of the real
integration directions. The coefficient functions stay smooth at height zero. -/
def Lift (Z : Param n → ComplexConfig 2 n) (K : Set (Config 2 n)) (b : ℝ)
    (v : Param n) (r : Param n → ℝ) : Prop :=
  ∃ c : Index n → Param n → ℂ, (∀ i, Regular K b (c i)) ∧
    ∀ p ∈ box K b, fderiv ℝ Z p v = r p • ∑ i, c i p • fderiv ℝ Z p (along i)

/-- A test derivative with the same vanishing factor as the displacement. -/
def Varies {K : Set (Config 2 n)} {b : ℝ} (a : Amplitude K b)
    (v : Param n) (r : Param n → ℝ) : Prop :=
  ∃ a' : Amplitude K b, ∀ p ∈ box K b, fderiv ℝ a.val p v = (r p : ℂ) * a'.val p

/-- Only the composed kernel at positive heights has a growth requirement. -/
def Growth (Z : Param n → ComplexConfig 2 n) (F : ComplexConfig 2 n → ℂ)
    (K : Set (Config 2 n)) (b : ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ p ∈ interiorBox K b, p.1 ^ N * ‖F (Z p)‖ ≤ C

def pairing (Z : Param n → ComplexConfig 2 n) (F : ComplexConfig 2 n → ℂ)
    {K : Set (Config 2 n)} {b : ℝ} (a : Amplitude K b) (e s : ℝ) : ℂ :=
  ∫ x, F (Z (e, s, x)) * a.val (e, s, x)

#check @radial
#print axioms radial
#check @slide
#print axioms slide
#check @axis
#print axioms axis
#check @along
#print axioms along
#check @box
#print axioms box
#check @interiorBox
#print axioms interiorBox
#check @box_compact
#print axioms box_compact
#check @interior_subset
#print axioms interior_subset
#check @Regular
#print axioms Regular
#check @Amplitude
#print axioms Amplitude
#check @Lift
#print axioms Lift
#check @Varies
#print axioms Varies
#check @Growth
#print axioms Growth
#check @pairing
#print axioms pairing

end StressTensor.IsingIII.DoubleCone.Boundary
end
