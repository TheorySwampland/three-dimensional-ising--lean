module

public import UniqueCFT.Lattice.Report.HiddenFactor
public import UniqueCFT.Lattice.Report.HiddenLaw

/-! Normalizing arbitrary simultaneous exact hidden-cell pins has
strictly positive cost in the true critical-law marginal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D Mixing MeasureTheory
open Entropy (Pattern readPattern cylinder)
open Seam (cell)
open Response.Block (owner owner_eq owner_mem)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)

/-- The free sites of a record carry an output but no hidden pin. -/
abbrev Mask := ∀ i, Option (H.State i)

def evidence (J : Finset Site) (b : Site → P.menu.A) (u : H.Mask) :=
  factors J fun i => H.weight i (b i) (u i)

def mass (J : Finset Site) (b : Site → P.menu.A) (u : H.Mask) :=
  ∫ σ, H.evidence J b u σ ∂ν.val.toMeasure

theorem evidence_nonneg (J : Finset Site) (b : Site → P.menu.A) (u : H.Mask)
    (σ : SpinConfiguration) : 0 ≤ H.evidence J b u σ :=
  factors_nonneg (fun i _ => H.weight_nonneg i (b i) (u i)) σ

theorem evidence_local (J : Finset Site) (b : Site → P.menu.A) (u : H.Mask) :
    SpinLocal (J.biUnion (cell D)) (H.evidence J b u) :=
  factors_local fun i _ => H.weight_local i (b i) (u i)

theorem realizes (u : H.Mask) :
    ∃ σ : SpinConfiguration, ∀ i, ∀ v : H.State i, u i = some v →
      readPattern (cell D i) σ = v.1 := by
  let w (i : Site) : Pattern (cell D i) :=
    match u i with
    | none => fun _ => false
    | some v => v.1
  let σ := fun j => w (owner D j) ⟨j,owner_mem V.pos j⟩
  have he (j i : Site) (hi : j ∈ cell D i) : σ j = w i ⟨j,hi⟩ := by
    have hx := owner_eq V.pos hi
    subst i
    rfl
  refine ⟨σ,fun i v hv => ?_⟩
  have hu : readPattern (cell D i) σ = w i := funext fun j => he _ _ j.property
  simpa only [w,hv] using hu

theorem mass_pos (J : Finset Site) (b : Site → P.menu.A) (u : H.Mask) :
    0 < H.mass J b u := by
  obtain ⟨σ,hσ⟩ := H.realizes u
  have hp : 0 < H.evidence J b u σ := by
    refine Finset.prod_pos fun i _ => ?_
    change 0 < H.weight i (b i) (u i) σ
    cases h : u i with
    | none => exact ((V.copies i).kernel σ).positive _
    | some v =>
      simp only [weight, Collar.pin, hσ i v h, ite_true, mul_one]
      exact H.atom_pos i (b i) v
  let S := J.biUnion (cell D)
  have hs : cylinder (readPattern S σ) ⊆ Function.support (H.evidence J b u) := by
    intro τ hτ
    have he := H.evidence_local J b u σ τ (fun i hi =>
      (congrFun (show readPattern S τ = readPattern S σ from hτ) ⟨i,hi⟩).symm)
    exact (hp.trans_eq he).ne'
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (H.evidence_nonneg J b u)
    ((H.evidence_local J b u).integrable ν.val)]
  exact (ENNReal.toReal_pos_iff.mp (pattern_positive ν (readPattern S σ))).1.trans_le
    (measure_mono hs)

end UniqueCFT.Report.Hidden
end
