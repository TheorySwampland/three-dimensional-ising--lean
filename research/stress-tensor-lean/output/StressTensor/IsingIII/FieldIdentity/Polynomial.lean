module

public import UniqueCFT.Field.Ordered.LocalTotal
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Conformal.Spectrum.Net
public import UniqueCFT.Conformal.Domain.WordSmooth
public import UniqueCFT.Field.Spectrum.TimeShift

/-! # Local magnetic polynomial vectors and their translation buffer -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain

/-- Compact real magnetic tests, all supported in the designated open
set. The empty word is included. -/
def LocalWord (O : Set (Point 2)) (v : List RealTest) : Prop :=
  ∀ f ∈ v, HasCompactSupport (f : Point 2 → ℝ) ∧ tsupport (f : Point 2 → ℝ) ⊆ O

/-- The complex linear span, before taking any closure. -/
def polynomial (R : WightmanFamily 2) (O : Set (Point 2)) : Submodule ℂ (GNS.space R) :=
  Submodule.span ℂ {x | ∃ v, LocalWord O v ∧ x = GNS.vector R v}

variable {R : WightmanFamily 2} {μ : FieldLaw} {O V : Set (Point 2)}

theorem vector_mem (R : WightmanFamily 2) {v : List RealTest} (hv : LocalWord O v) :
    GNS.vector R v ∈ polynomial R O :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem vacuum_mem (R : WightmanFamily 2) (O : Set (Point 2)) :
    GNS.vacuum R ∈ polynomial R O :=
  vector_mem (v := []) R (by intro f hf; contradiction)

theorem polynomial_mono (R : WightmanFamily 2) (ho : V ⊆ O) :
    polynomial R V ≤ polynomial R O := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  exact vector_mem R (fun f hf => ⟨(hv f hf).1, (hv f hf).2.trans ho⟩)

theorem polynomial_domain (R : WightmanFamily 2) (O : Set (Point 2)) :
    polynomial R O ≤ GNS.domain R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, _, rfl⟩
  exact GNS.vector_mem R v

theorem polynomial_smooth (R : WightmanFamily 2) (e : Point 2)
    {x : GNS.space R} (hx : x ∈ polynomial R O) : SmoothVector (GNS.timeGroup R e) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, _, rfl⟩ := hx
    exact GNS.vector_smooth R e v
  | zero =>
    unfold SmoothVector
    simp only [map_zero]
    exact contDiff_const
  | add x y _ _ ihx ihy =>
    unfold SmoothVector
    simp only [map_add]
    exact ContDiff.add ihx ihy
  | smul c x _ ih =>
    unfold SmoothVector
    simp only [map_smul]
    exact ContDiff.const_smul c ih

/-- Hilbert-space cyclicity in any nonempty physical open set. -/
theorem dense_of_pair {E : Wick.Euclidean 2} (h : Wick.Pair E R)
    (ho : IsOpen O) (hn : O.Nonempty) :
    Dense (polynomial R O : Set (GNS.space R)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  apply h.zero_of_local_orthogonal ho hn
  intro v hv
  exact (Submodule.mem_orthogonal' _ _).mp hu _
    ((polynomial R O).le_topologicalClosure (vector_mem R hv))

theorem polynomial_dense (hR : IsWightmanReconstruction μ R)
    (ho : IsOpen O) (hn : O.Nonempty) : Dense (polynomial R O : Set (GNS.space R)) :=
  dense_of_pair (Wick.actualPair hR) ho hn

theorem LocalWord.shift {v : List RealTest} (hv : LocalWord V v) {a : Point 2}
    (ha : ∀ y ∈ V, y + a ∈ O) : LocalWord O (v.map (GNS.shift a)) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  refine ⟨(hv g hg).1.comp_homeomorph (Homeomorph.subRight a), ?_⟩
  intro y hy
  simpa only [sub_add_cancel] using ha (y-a) ((hv g hg).2 ((Wick.shift_support _ _ _).mp hy))

theorem polynomial_move (R : WightmanFamily 2) (e : Point 2) {t : ℝ}
    (ha : ∀ y ∈ V, y + t • e ∈ O) {x : GNS.space R} (hx : x ∈ polynomial R V) :
    (GNS.timeGroup R e).U t x ∈ polynomial R O := by
  suffices polynomial R V ≤ (polynomial R O).comap ((GNS.timeGroup R e).U t).toLinearMap from
    this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  change (GNS.timeGroup R e).U t (GNS.vector R v) ∈ polynomial R O
  rw [GNS.timeGroup_vector]
  exact vector_mem R (hv.shift ha)

/-- A smaller nonempty ball allows the same time interval for all word
lengths and all their linear combinations. -/
theorem polynomial_buffer (R : WightmanFamily 2) (e : Point 2)
    (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x ∈ polynomial R V,
        (GNS.timeGroup R e).U t x ∈ polynomial R O := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho p hp
  have hv : Continuous (fun t : ℝ => t • e) := continuous_id.smul continuous_const
  have hm : ∀ᶠ t : ℝ in 𝓝 0, ‖t • e‖ < r/2 :=
    hv.norm.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hr))
  obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨Metric.ball p (r/2), Metric.isOpen_ball, ⟨p, Metric.mem_ball_self (half_pos hr)⟩,
    δ, hδ, ?_⟩
  intro t h x hx
  apply polynomial_move R e _ hx
  intro y hy
  apply hb
  have hty : dist (y + t • e) y < r/2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact ht (by simpa [Real.dist_eq] using h)
  exact Metric.mem_ball.mpr ((dist_triangle _ y p).trans_lt
    ((add_lt_add hty (Metric.mem_ball.mp hy)).trans_eq (add_halves r)))

end StressTensor.IsingIII.FieldIdentity
