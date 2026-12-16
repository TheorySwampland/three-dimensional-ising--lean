module

public import UniqueCFT.Entropy.Loop.Info
public import UniqueCFT.Entropy.PlaneFinite

/-! Loop information estimates for the square-root state of a binary
field. The two sides of every exterior pair are evaluated through finite
regions. Shift and orientation parameters share a single measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Set
open scoped Topology

variable {ι Ω X : Type*} [DecidableEq ι] [MeasurableSpace Ω]

/-- The exterior term in the loop is a limit of finite-volume mutual
informations, with no infinite-volume purity assumption. -/
theorem exterior_limit [Infinite ι] (ν : ProbabilityMeasure (ι → Bool))
    {A B : Set ι} (ha : A.Finite) (hb : B.Finite) (h : A ⊆ B) :
    Tendsto (fun U => Entropy.cmi (Entropy.finiteEntropy ν U) ha.toFinset ∅ (U \ hb.toFinset))
      atTop (𝓝 (mutualInfo (fromFinite (Entropy.regionEntropy ν)) A Bᶜ)) := by
  have ht : ha.toFinset ⊆ hb.toFinset := by
    intro i hi
    simpa only [Finite.mem_toFinset] using h (ha.mem_toFinset.mp hi)
  have he : A ∪ Bᶜ = (B \ A)ᶜ := by ext i; simp; tauto
  have hs : (hb.sdiff : (B \ A).Finite).toFinset = hb.toFinset \ ha.toFinset := by ext i; simp
  rw [mutualInfo, he, fromFinite.pure, fromFinite.pure, fromFinite.finite ha,
    fromFinite.finite hb, fromFinite.finite (hb.sdiff : (B \ A).Finite), hs]
  exact Entropy.tendsto_finiteEntropy_exterior ν ht

variable (μ : Measure Ω) (e : Ω → ι → X) (S : Finset ι → ℝ)

/-- Entropy averaged over placements of the lattice in the physical plane. -/
def placedEntropy (A : Set X) : ℝ := ∫ u, fromFinite S (e u ⁻¹' A) ∂μ

omit [DecidableEq ι] in
theorem placedEntropy_pure [Infinite ι] (A : Set X) :
    placedEntropy μ e S Aᶜ = placedEntropy μ e S A := by
  simp only [placedEntropy, preimage_compl, fromFinite.pure]

/-- The four entropies are averaged on precisely the same mesh.
Only the sampled union has to be finite, almost surely. -/
structure FiniteContact (H U V : Set X) : Prop where
  overlap : U ∩ V ⊆ H
  finite : ∀ᵐ u ∂μ, (e u ⁻¹' (H ∪ U ∪ V)).Finite
  base : Integrable (fun u => fromFinite S (e u ⁻¹' H)) μ
  left : Integrable (fun u => fromFinite S (e u ⁻¹' (H ∪ U))) μ
  right : Integrable (fun u => fromFinite S (e u ⁻¹' (H ∪ V))) μ
  both : Integrable (fun u => fromFinite S (e u ⁻¹' (H ∪ U ∪ V))) μ

variable {μ e S}

theorem FiniteContact.nonneg {H U V : Set X} (h : FiniteContact μ e S H U V)
    (hs : Entropy.Submodular S) : 0 ≤ conditional (placedEntropy μ e S) H U V := by
  have h₁ := h.left.add h.right
  have h₂ := h₁.sub h.base
  simp only [Pi.add_def, Pi.sub_def] at h₁ h₂
  rw [conditional, placedEntropy, placedEntropy, placedEntropy, placedEntropy,
    ← integral_add h.left h.right, ← integral_sub h₁ h.base,
    ← integral_sub h₂ h.both]
  apply integral_nonneg_of_ae
  filter_upwards [h.finite] with u hu
  simp only [preimage_union] at hu ⊢
  exact fromFinite.nonneg hs
    ((hu.subset subset_union_left).subset subset_union_left)
    ((hu.subset subset_union_left).subset subset_union_right)
    (hu.subset subset_union_right) (fun _ hx => h.overlap hx)

/-- The finite-lattice inputs to the upper bound for J* reduce to two
separated mutual informations. -/
theorem LoopEntropy.observable_le_of_lattice {q : LoopEntropy X}
    (ν : ProbabilityMeasure (ι → Bool)) (he : q.S = placedEntropy μ e (Entropy.regionEntropy ν))
    (h₀ : FiniteContact μ e (Entropy.regionEntropy ν) (q.U ∪ q.V) q.gap₁ q.gap₂)
    (h : ∀ j ∈ Finset.Ico (4 : ℕ) 12, FiniteContact μ e (Entropy.regionEntropy ν)
      (q.piece j).base (q.piece j).left (q.piece j).right) :
    q.observable ≤ q.separated := by
  apply observable_le
  constructor
  · rw [he]
    exact h₀.nonneg (Entropy.regionEntropy_submodular ν)
  · intro j hj
    rw [he]
    exact (h j hj).nonneg (Entropy.regionEntropy_submodular ν)

end UniqueCFT.Geometry
end
