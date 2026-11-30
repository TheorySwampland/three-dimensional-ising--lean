module

public import NonzeroQFT.RegularityOrder
public import NonzeroQFT.HankelNormal
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Reachability of the ordered locus by shifts of cuts strict at the original configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set Metric
open scoped Topology

/-- The common translations and the strict native cut directions used in §5.3.
A cut moves precisely the labels whose projected coordinate exceeds its level. -/
inductive IsStrictCutGenerator {n : ℕ} (x : Config 2 n) : Config 2 n → Prop where
  | translation (v : Point 2) : IsStrictCutGenerator x (fun _ => v)
  | coordinate (i : Fin 3) (t : ℝ) (h : ∀ a, x a i ≠ t) :
      IsStrictCutGenerator x (fun a => if t < x a i then Pi.single i 1 else 0)
  | diagonal (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (h : ∀ a, x a i + x a j ≠ t) :
      IsStrictCutGenerator x (fun a =>
        if t < x a i + x a j then Pi.single i 1 + Pi.single j 1 else 0)

/-- Every nontranslation generator is the forward-normal displacement of an
actual native lattice mirror, with a strict gap for all labels at the center. -/
theorem IsStrictCutGenerator.translation_or_native {n : ℕ} {x v : Config 2 n}
    (h : IsStrictCutGenerator x v) :
    (∃ u : Point 2, v = fun _ => u) ∨
      ∃ (m : FieldMirror) (u : Point 2) (t : ℝ), IsForwardNormal m u ∧
        (∀ a, m.level (x a) ≠ t) ∧ v = fun a => if t < m.level (x a) then u else 0 := by
  cases h with
  | translation u => exact Or.inl ⟨u, rfl⟩
  | coordinate i t h =>
    exact Or.inr ⟨coordinateFieldMirror i, _, t, coordinate_isForwardNormal i, h, rfl⟩
  | diagonal i j hij t h =>
    exact Or.inr ⟨negativeDiagonalFieldMirror i j hij, _, t, negativeDiagonal_isForwardNormal i j hij,
      h, rfl⟩

/-- Real linear combinations of the cut and translation directions available at `x`. -/
def strictCutSpan {n : ℕ} (x : Config 2 n) : Submodule ℝ (Config 2 n) :=
  Submodule.span ℝ {v | IsStrictCutGenerator x v}

/-- A finite coordinate basis for the reachable space can be chosen from the
individual strict cut generators. This keeps each coordinate eligible for the
single-cut continuation estimate. -/
theorem exists_basis_strictCutSpan {n : ℕ} (x : Config 2 n) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (strictCutSpan x))) ℝ (strictCutSpan x),
      ∀ i, IsStrictCutGenerator x (b i) := by
  let V := strictCutSpan x
  let S : Set V := {v | IsStrictCutGenerator x (v : Config 2 n)}
  have hS : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ S := by
    apply top_le_iff.mpr
    apply (Submodule.span_val_image_eq_iff V S).mp
    have h : Subtype.val '' S = {v : Config 2 n | IsStrictCutGenerator x v} := by
      ext v
      exact ⟨fun ⟨w, hw, he⟩ => he ▸ hw,
        fun hv => ⟨⟨v, Submodule.subset_span hv⟩, hv, rfl⟩⟩
    rw [h]
    rfl
  let b := Module.Basis.ofSpan hS
  let e := b.indexEquiv (Module.finBasis ℝ V)
  refine ⟨b.reindex e, fun i => ?_⟩
  exact Module.Basis.ofSpan_subset hS ⟨e.symm i, (Module.Basis.reindex_apply b e i).symm⟩

private theorem exists_cut_separating_levels {n : ℕ} (u : Fin n → ℝ)
    {a b : Fin n} (hab : u a ≠ u b) :
    ∃ t : ℝ, (∀ j, u j ≠ t) ∧ ((u a < t ∧ t < u b) ∨ (u b < t ∧ t < u a)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨t, ht, hx⟩ := (Ioo_infinite h).exists_notMem_finite (finite_range u)
    exact ⟨t, fun j hj => hx ⟨j, hj⟩, Or.inl ht⟩
  · obtain ⟨t, ht, hx⟩ := (Ioo_infinite h).exists_notMem_finite (finite_range u)
    exact ⟨t, fun j hj => hx ⟨j, hj⟩, Or.inr ht⟩

/-- Each coordinate difference of distinct labels detects at least one allowed
generator. When the original projections tie, a sum-normal cut breaks the tie. -/
theorem exists_strictCutGenerator_coordinate_ne {n : ℕ} (x : Config 2 n) (hx : Function.Injective x)
    (i : Fin 3) {a b : Fin n} (hab : a ≠ b) :
    ∃ v : Config 2 n, IsStrictCutGenerator x v ∧ v a i ≠ v b i := by
  by_cases h : x a i = x b i
  · obtain ⟨j, hj⟩ : ∃ j, x a j ≠ x b j := by
      by_contra! h'
      exact hab (hx (funext h'))
    have hij : i ≠ j := fun he => hj (he ▸ h)
    have hdiff : x a i + x a j ≠ x b i + x b j := by simpa only [h, ne_eq, add_right_inj] using hj
    obtain ⟨t, ht, horder⟩ := exists_cut_separating_levels (fun k => x k i + x k j) hdiff
    refine ⟨_, IsStrictCutGenerator.diagonal i j hij t ht, ?_⟩
    rcases horder with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simp [not_lt.mpr ha.le, hb, hij]
    · simp [ha, not_lt.mpr hb.le, hij]
  · obtain ⟨t, ht, horder⟩ := exists_cut_separating_levels (fun k => x k i) h
    refine ⟨_, IsStrictCutGenerator.coordinate i t ht, ?_⟩
    rcases horder with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simp [not_lt.mpr ha.le, hb]
    · simp [ha, not_lt.mpr hb.le]

/-- Distinct-axis configurations form a dense set in the affine space generated
by all cuts valid at the original separated configuration. -/
theorem dense_distinctAxisProjections_strictCutSpan {n : ℕ} (x : Config 2 n)
    (hx : Function.Injective x) :
    Dense {v : strictCutSpan x | DistinctAxisProjections (x + (v : Config 2 n))} := by
  classical
  let V := strictCutSpan x
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  let U (i : Fin 3) (p : P) : Set V := {v |
    (x + (v : Config 2 n)) p.val.1 i ≠ (x + (v : Config 2 n)) p.val.2 i}
  have hopen (i : Fin 3) (p : P) : IsOpen (U i p) := by
    exact (isClosed_eq (f := fun v : V => (x + (v : Config 2 n)) p.val.1 i)
      (g := fun v : V => (x + (v : Config 2 n)) p.val.2 i) (by fun_prop) (by fun_prop)).isOpen_compl
  have hdense (i : Fin 3) (p : P) : Dense (U i p) := by
    obtain ⟨s, hs, hdiff⟩ := exists_strictCutGenerator_coordinate_ne x hx i p.property
    let v : V := ⟨s, Submodule.subset_span hs⟩
    apply dense_iff_inter_open.mpr
    intro W hW hne
    obtain ⟨z, hz⟩ := hne
    by_cases h : z ∈ U i p
    · exact ⟨z, hz, h⟩
    · have heq : x p.val.1 i + (z : Config 2 n) p.val.1 i =
          x p.val.2 i + (z : Config 2 n) p.val.2 i := Classical.not_not.mp h
      have hpath : Continuous (fun t : ℝ => z + t • v) := continuous_const.add (continuous_id.smul continuous_const)
      have hzero : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by simpa using hpath.tendsto 0
      have hw := (hzero.eventually (hW.mem_nhds hz)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨t, ht, htz⟩ := (hw.and self_mem_nhdsWithin).exists
      refine ⟨z + t • v, ht, ?_⟩
      change x p.val.1 i + ((z : Config 2 n) p.val.1 i + t * s p.val.1 i) ≠
        x p.val.2 i + ((z : Config 2 n) p.val.2 i + t * s p.val.2 i)
      simpa only [← add_assoc, heq, ne_eq, add_right_inj] using
        (mul_right_injective₀ (show t ≠ 0 from ne_of_gt htz)).ne hdiff
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hd : Dense (⋂ i : Fin 3, ⋂ p : P, U i p) := dense_iInter_of_isOpen
    (fun i => isOpen_iInter_of_finite (hopen i))
    (fun i => dense_iInter_of_isOpen (hopen i) (hdense i))
  refine hd.mono (fun v hv i a b hab => ?_)
  by_contra hne
  exact (mem_iInter.mp (mem_iInter.mp hv i) ⟨(a,b), hne⟩) hab

/-- Arbitrarily small finite linear combinations of the original strict cut
directions reach points admitting the ordered-coordinate analytic chart. -/
theorem exists_distinctAxisProjections_close_in_strictCutSpan {n : ℕ}
    (x : Config 2 n) (hx : Function.Injective x) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ strictCutSpan x, ‖v‖ < ε ∧ DistinctAxisProjections (x + v) := by
  obtain ⟨v, hv, hd⟩ := (dense_distinctAxisProjections_strictCutSpan x hx).exists_dist_lt 0 hε
  exact ⟨v, v.2, by simpa using hd, hv⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
