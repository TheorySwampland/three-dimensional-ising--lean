module

public import UniqueCFT.Lattice.Report.Profile.NearFormula
public import UniqueCFT.Lattice.Report.Profile.NearFrame
public import UniqueCFT.Lattice.Report.Profile.NearProduct
public import UniqueCFT.Lattice.Report.Arc.Far.UniformNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spectral cutoff is chosen before the compact set and before
the vectors in every insertion. The translated pair only pays a fixed
power of its displacement, after the order of the estimate is fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile Filter Set
open Arc.Far (Sample Spectrum)
open Rigidity.Profile.Short (Nodes gapGrid back fixed free binary difference scale level zone)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : Option ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {b : ℕ} {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {A : ∀ j, V j ≃L[ℝ] V j} {J : ∀ j, V j →ₗ[ℝ] Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {U : ∀ e, Local B Y →ₗ[B] Mark B (E e)}
    {M : ∀ e, Mark B (E e) →ₗ[B] Local B Y}

variable [FiniteDimensional ℝ Z] [Fintype Y] {c : Null.Base B}
    {w : Radial.Weight} {a : Y} {q : B ⊗[ℝ] Radial.Space Y}

omit [Nontrivial ι] [CompleteSpace Z] in
theorem near_uniform (i : ι) (hb : 2 ≤ b)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ Resampling.extended c w a q, L X = 0)
    (hq : Resampling.RegularEnergy w a q)
    (hs : Spectrum (E := fun e => Mark B (E e)) c w a q U M)
    (hU : let _ := localTopology Y; ∀ e, ScalarRead (U e))
    (D : Mark B H →ₗ[ℝ] Z) (A : ∀ j, V j ≃L[ℝ] V j) (J : ∀ j, V j →ₗ[ℝ] Local B Y) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ R : Finset ℝ, ∀ T : Finset ℝ, R ⊆ T →
      ∃ p : ℕ, ∀ v : ∀ j, V j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z : Nodes ι,
        (∀ j, ‖v j‖ ≤ (b:ℝ)^n) → ∀ s : Sample {j : ι // j ≠ i} 1 2,
        s.H = (b:ℝ)^n → s.u = placeGrid z (some i) →
        (∀ j, s.v j = placeGrid z (some j.val)) →
        s.R ^ N * ‖remnant L D U M T i z (travel A J v n)‖ ≤
          C * ((b:ℝ)^n)^Q * (extent (gapGrid i z))^p := by
  let V' := fun j : {j : ι // j ≠ i} => V (some j.val)
  let A' : ∀ j, V' j ≃L[ℝ] V' j := fun j => A (some j.val)
  let J' : ∀ j, V' j →ₗ[ℝ] Local B Y := fun j => J (some j.val)
  let g := ProbeFrame.sample (b := b) (V := V')
  have hf := ProbeFrame.framed A' J' a hb
  obtain ⟨Q,hQ⟩ := hf.uniform_norm ((Sample.short_u _ _ _).pull g)
    ((Sample.near_width _ _ _).pull g) hL hz hq D hs hU
  obtain ⟨q',hh⟩ := near_product hb (A (some i)) (A none) (J (some i)) (J none)
  refine ⟨Q+q',fun N => ?_⟩
  obtain ⟨R,hR⟩ := hQ N
  refine ⟨R,fun T hT => ?_⟩
  obtain ⟨p,C,hC,hc⟩ := hR T hT
  refine ⟨p,fun v => ?_⟩
  obtain ⟨K,hK,hk⟩ := hh p (v (some i)) (v none)
  refine ⟨C*K,by positivity,?_⟩
  intro n z hv s hn hu hx
  let t : ProbeFrame b V' :=
    ⟨s,n,hn,fun j => v (some j.val),fun j => by rw [hn]; exact hv _⟩
  have ht : ProbeFrame.marks A' J' t = outside i z (travel A J v n) := by
    unfold ProbeFrame.marks outside Far.omitAt
    congr 1
    · exact Subsingleton.elim _ _
    funext j
    rw [show t.sample.v j = placeGrid z (some j.val) from hx j]
    rfl
  let X := center i z (travel A J v n)
  have he := hc X t
  change s.R ^ N * ‖D (L (prod B Y (ProbeFrame.marks A' J' t)
    (shiftA B Y s.u (X - ∑ e ∈ T, M e (U e X)))))‖ ≤ C * s.H ^ Q * Far.total p X at he
  rw [ht,hu,hn] at he
  have hl := hk n (gapGrid i z)
  rw [←real_norm] at hl
  refine he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_)
  rw [pow_add,Rigidity.Profile.extent]
  ring

end UniqueCFT.Report.Profile
end
