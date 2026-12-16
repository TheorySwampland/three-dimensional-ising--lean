module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Basic.Sign.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.EquivFin

/-! Curve selection for a finite family of real analytic germs.
The sign version also handles Boolean combinations, by keeping a
single recurrent sign vector on a finite family of functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set SignType
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def CurveSelect (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f g : Finset (E → ℝ)), (∀ F ∈ f, AnalyticAt ℝ F 0) → (∀ G ∈ g, AnalyticAt ℝ G 0) →
    (∃ᶠ x in 𝓝 (0:E), (∀ F ∈ f, F x = 0) ∧ ∀ G ∈ g, 0 < G x) →
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ F ∈ f, F (γ t) = 0) ∧ ∀ G ∈ g, 0 < G (γ t)

def SignSelect (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : ι → E → ℝ) (k : ι → SignType),
    (∀ i, AnalyticAt ℝ (p i) 0) →
    (∃ᶠ x in 𝓝 (0:E), ∀ i, sign (p i x) = k i) →
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ i, sign (p i (γ t)) = k i

theorem SignSelect.arbitrary (h : SignSelect E) {ι : Type*} [Fintype ι]
    (p : ι → E → ℝ) (k : ι → SignType) (hp : ∀ i, AnalyticAt ℝ (p i) 0)
    (hx : ∃ᶠ x in 𝓝 (0:E), ∀ i, sign (p i x) = k i) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ i, sign (p i (γ t)) = k i := by
  let e := Fintype.equivFin ι
  obtain ⟨γ,hγ,h₀,ht⟩ := h (p ∘ e.symm) (k ∘ e.symm) (fun i => hp _)
    (hx.mono fun _ h _ => h _)
  exact ⟨γ,hγ,h₀,ht.mono fun t ht i => by simpa [Function.comp_apply] using ht (e i)⟩

theorem SignSelect.invariant (h : SignSelect E) {P : E → Prop}
    (s : Finset (E → ℝ)) (hs : ∀ f ∈ s, AnalyticAt ℝ f 0)
    (he : ∀ x y : E, (∀ f ∈ s, sign (f x) = sign (f y)) → P x → P y)
    (hp : ∃ᶠ x in 𝓝 (0:E), P x) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), P (γ t) := by
  classical
  have hh : ∃ᶠ x in 𝓝 (0:E), ∃ k : ↥s → SignType, P x ∧ ∀ f : ↥s, sign (f.val x) = k f :=
    hp.mono fun x hx => ⟨fun f => sign (f.val x),hx,fun _ => rfl⟩
  obtain ⟨k,hk⟩ := frequently_exists.mp hh
  obtain ⟨x,hx,hx'⟩ := hk.exists
  obtain ⟨γ,hγ,h₀,ht⟩ := h.arbitrary (fun f : ↥s => f.val) k
    (fun f => hs _ f.property) (hk.mono fun _ h => h.2)
  refine ⟨γ,hγ,h₀,ht.mono fun t h => he x (γ t) (fun f hf => ?_) hx⟩
  exact (hx' ⟨f,hf⟩).trans (h ⟨f,hf⟩).symm

theorem SignSelect.curve (h : SignSelect E) : CurveSelect E := by
  classical
  intro f g hf hg hp
  refine h.invariant (f ∪ g) (fun u hu => (Finset.mem_union.mp hu).elim (hf u) (hg u)) ?_ hp
  intro x y he hx
  constructor
  · intro u hu
    exact sign_eq_zero_iff.mp ((he u (Finset.mem_union_left _ hu)).symm.trans
      (sign_eq_zero_iff.mpr (hx.1 u hu)))
  intro u hu
  exact sign_eq_one_iff.mp ((he u (Finset.mem_union_right _ hu)).symm.trans
    (sign_eq_one_iff.mpr (hx.2 u hu)))

end UniqueCFT.Rigidity
end
