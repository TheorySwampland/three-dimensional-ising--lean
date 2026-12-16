module

public import UniqueCFT.Lattice.Transfer.MovingBox
public import UniqueCFT.Lattice.Transfer.FreeInsertion
public import UniqueCFT.Lattice.PlaneSupport

/-!
# A proxy uniform over all distant tests in the thermodynamic state

The matrix and the observed finite portion of the plane are fixed in
this limit. A single subsequence suffices to preserve every remote pairing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Topology Matrix.Norms.L2Operator

variable {ν : CriticalState} {U E : Finset PlaneSite} {S A : Finset Site}
    {f : ℕ → SpinConfiguration → ℝ} {F : SpinConfiguration → ℝ}
    {D : Site → Prop} {C δ : ℝ}

def spinAction (ρ : ProbabilityMeasure (PlaneSite → Bool)) (E : Finset PlaneSite)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (σ : SpinConfiguration) : ℝ :=
  insertAt ρ E B (planeRead σ)

theorem spinAction_local (ρ : ProbabilityMeasure (PlaneSite → Bool)) (E : Finset PlaneSite)
    (B : Matrix (Pattern U) (Pattern U) ℝ) :
    SpinLocal ((U ∪ E).image planeEmbed) (spinAction ρ E B) := by
  intro σ τ he
  have hu : readPattern U (planeRead σ) = readPattern U (planeRead τ) :=
    funext fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ i.prop))
  have hz : readPattern E (planeRead σ) = readPattern E (planeRead τ) :=
    funext fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ i.prop))
  simp only [spinAction, insertAt, hu, hz]

theorem spinAction_tendsto (ν : CriticalState) (hd : Disjoint U E)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (σ : SpinConfiguration) :
    Tendsto (fun n => spinAction (planeBoxLaw n) E B σ) atTop
      (𝓝 (spinAction (planeLaw ν) E B σ)) := by
  let z := readPattern E (planeRead σ)
  have h (u : Pattern U) : Tendsto (fun n => Real.sqrt (pair (planeBoxLaw n) U E u z))
      atTop (𝓝 (Real.sqrt (pair (planeLaw ν) U E u z))) := by
    simp only [pair, ← cylinder_split_symm hd rfl]
    exact (planeBoxLaw_converges ν _ _).sqrt
  have hp : 0 < pair (planeLaw ν) U E (readPattern U (planeRead σ)) z := by
    rw [pair, ← cylinder_split_symm hd rfl]
    exact planeLaw_weight_pos ν _
  unfold spinAction insertAt vacuumAction Matrix.mulVec dotProduct
  exact (tendsto_finsetSum _ fun i _ => (h i).const_mul _).div
    (h _) (Real.sqrt_pos.mpr hp).ne'

/-- Conditions on a single bounded pointwise realization of all pairings. -/
def ProxyFor (ν : CriticalState) (A : Finset Site) (D : Site → Prop)
    (F : SpinConfiguration → ℝ) (C δ : ℝ) : Prop :=
  ∃ W : SpinConfiguration → ℝ, SpinLocal A W ∧ (∀ σ, |W σ| ≤ C) ∧
    ∀ (T : Finset Site), (∀ i ∈ T, D i) → ∀ G : SpinConfiguration → ℝ,
      SpinLocal T G → (∀ σ, |G σ| ≤ 1) →
      |(∫ σ, F σ * G σ ∂ν.val.toMeasure) - ∫ σ, W σ * G σ ∂ν.val.toMeasure| ≤ δ

theorem select_eventual {X : Type*} [Nonempty X] {P : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) : ∃ f : ℕ → X, ∀ᶠ n in atTop, P n (f n) := by
  refine ⟨fun n => if hx : ∃ x, P n x then hx.choose else Classical.arbitrary X, ?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem limit_proxy (ν : CriticalState)
    (hl : SpinLocal S F) (hf : ∀ n, SpinLocal S (f n))
    (ht : ∀ σ, Tendsto (fun n => f n σ) atTop (𝓝 (F σ)))
    (h : ∀ᶠ n in atTop, ∃ W : SpinConfiguration → ℝ,
      SpinLocal A W ∧ (∀ σ, |W σ| ≤ C) ∧
      ∀ (T : Finset Site), (∀ i ∈ T, D i) → ∀ G : SpinConfiguration → ℝ,
        SpinLocal T G → (∀ σ, |G σ| ≤ 1) →
        |freeAverage n (fun σ => f n σ * G σ) - freeAverage n (fun σ => W σ * G σ)| ≤ δ) :
    ProxyFor ν A D F C δ := by
  obtain ⟨W, hw⟩ := select_eventual h
  obtain ⟨w, φ, hφ, lw, bw, tw⟩ := local_subsequence (hw.mono fun _ hn => hn.1)
    (hw.mono fun _ hn => hn.2.1)
  refine ⟨w, lw, bw, ?_⟩
  intro T hT G lg bg
  have hw' := hφ.tendsto_atTop.eventually hw
  have ha := moving_box_pair ν hφ.tendsto_atTop hl
    (f := f ∘ φ) (.of_forall fun n => hf (φ n)) (fun σ => (ht σ).comp hφ.tendsto_atTop) lg
  have hb := moving_box_pair ν hφ.tendsto_atTop lw
    (f := W ∘ φ) (hw'.mono fun _ hn => hn.1) tw lg
  exact le_of_tendsto (ha.sub hb).abs (hw'.mono fun _ hn => hn.2.2 T hT G lg bg)

end UniqueCFT.Transfer
end
