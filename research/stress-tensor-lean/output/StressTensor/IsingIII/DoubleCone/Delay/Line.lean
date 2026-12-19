module

public import StressTensor.IsingIII.DoubleCone.Delay.Volume

/-! A one-complex-variable time line connects the Wick slice to the
real configuration with a positive vertical displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}

/-- The spatial coordinates stay fixed along this time contraction. -/
def contractTime (t : ℝ) (x : Point 2) : Point 2 := ![t * x 0, x 1, x 2]

def Stable (K : Set (Point 2)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, contractTime t x ∈ K

theorem stable_compact (hK : IsCompact K) (hk : K ⊆ cone) :
    ∃ L : Set (Point 2), IsCompact L ∧ L ⊆ cone ∧ K ⊆ L ∧ Stable L := by
  let F (p : ℝ × Point 2) := contractTime p.1 p.2
  have hc : Continuous F := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [F, contractTime] <;> fun_prop
  refine ⟨F '' (Icc (0 : ℝ) 1 ×ˢ K), (isCompact_Icc.prod hK).image hc, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
    change |t * x 0| + Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < 1
    rw [abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) _)
      (hk hx)
  · intro x hx
    refine ⟨(1,x), ⟨⟨zero_le_one, le_rfl⟩,hx⟩, ?_⟩
    funext i
    fin_cases i <;> simp [F, contractTime]
  · rintro u hu _ ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
    refine ⟨(u*t,x), ⟨⟨mul_nonneg hu.1 ht.1,
      (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩,hx⟩, ?_⟩
    simp [F, contractTime, mul_assoc]

def mapPoints (z : ComplexConfig 2 n) : ComplexConfig 2 n := gC ∘ z

def domain (n : ℕ) : Set (ComplexConfig 2 n) :=
  {z | z ∈ forwardTube n ∧ z ∈ positiveDenominator n ∧ mapPoints z ∈ forwardTube n}

theorem denom_open (n : ℕ) : IsOpen (positiveDenominator n) := by
  rw [positiveDenominator, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt continuous_const
  exact Complex.continuous_re.comp
    ((continuous_iff_continuousAt.mpr (fun x => (contDiffAt_dC x).continuousAt) : Continuous dC).comp (continuous_apply i))

theorem smooth_map {z : ComplexConfig 2 n} (hz : z ∈ positiveDenominator n) :
    ContDiffAt ℂ ∞ mapPoints z := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hn : dC (z i) ≠ 0 := fun he => (hz i).ne' (congrArg Complex.re he)
  exact (contDiffAt_gC hn).comp z (f := fun w : ComplexConfig 2 n => w i) (by fun_prop)

theorem domain_open (n : ℕ) : IsOpen (domain n) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hu : ∀ᶠ w in 𝓝 z, w ∈ forwardTube n := (forward_open n).mem_nhds hz.1
  have hv : ∀ᶠ w in 𝓝 z, w ∈ positiveDenominator n := (denom_open n).mem_nhds hz.2.1
  have hw : ∀ᶠ w in 𝓝 z, mapPoints w ∈ forwardTube n :=
    (smooth_map hz.2.1).continuousAt ((forward_open n).mem_nhds hz.2.2)
  exact hu.and (hv.and hw)

def timeLine (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) (t : ℂ) : ComplexConfig 2 n :=
  fun i => ![t * (X i 0 : ℂ) + ((e * c i : ℝ) : ℂ) * Complex.I, (X i 1 : ℂ), (X i 2 : ℂ)]

theorem line_real (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) (t : ℝ) :
    timeLine c e X t = verticalPoints c e (contractTime t ∘ X) := by
  funext i
  simp [timeLine, verticalPoints, shifted_apply, contractTime]

theorem line_imag (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) (t : ℝ) :
    timeLine c e X ((t : ℂ) * Complex.I) =
      wick ∘ (fun i => ![t * X i 0 + e * c i, X i 1, X i 2]) := by
  funext i j
  fin_cases j <;> simp [timeLine, wick]
  ring

theorem Safe.line_domain (hc : Safe K c b) (hk : K ⊆ cone) (ht : Stable K)
    {e : ℝ} (he : e ∈ Ioc 0 b) (hx : X ∈ cube K n) {t : ℝ} (hr : t ∈ Icc (0 : ℝ) 1) :
    timeLine c e X t ∈ domain n := by
  rw [line_real]
  have hu : contractTime t ∘ X ∈ cube K n := fun i => ht t hr _ (hx i)
  refine ⟨(hc.heights.vertical he.1 _).forward he.1,
    vertical_branch (fun i => hk (hu i)) c e, ?_⟩
  rw [mapPoints, ← sweep_one]
  exact (hc.sweep_margin he ⟨zero_le_one, le_rfl⟩ hu).forward he.1

#check @stable_compact
#print axioms stable_compact
#check @denom_open
#print axioms denom_open
#check @smooth_map
#print axioms smooth_map
#check @domain_open
#print axioms domain_open
#check @line_real
#print axioms line_real
#check @line_imag
#print axioms line_imag
#check @Safe.line_domain
#print axioms Safe.line_domain

end StressTensor.IsingIII.DoubleCone.Delay
end
