module

public import StressTensor.Lower.Radial.Transport
public import StressTensor.Bump.Tensor

/-! The restricted unit window and similarity hypotheses, used only on
disjoint positive probes. All tested tensor windows avoid both probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ R r c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {x : Point 2} {f g : RealTest} {v : Fin 3 → RealTest} {S : Ward.Reading}

structure Remote (x : Point 2) (r : ℝ) (f g : RealTest) : Prop where
  compact_f : HasCompactSupport ⇑f
  compact_g : HasCompactSupport ⇑g
  nonneg_f : ∀ y, 0 ≤ f y
  nonneg_g : ∀ y, 0 ≤ g y
  outside_f : tsupport ⇑f ⊆ outsideAt x r
  outside_g : tsupport ⇑g ⊆ outsideAt x r
  disjoint : Disjoint (tsupport ⇑f) (tsupport ⇑g)

theorem remote_at (hp : Pair R f g) (hv : Velocity R v) (hr : r ≤ R)
    (hx : x ∈ tsupport (strain v)) : Remote x r f g := by
  have hh : outsideAt x R ⊆ outsideAt x r := fun _ hy => lt_of_le_of_lt hr hy
  exact ⟨hp.left.compact,hp.right.compact,hp.left.nonneg,hp.right.nonneg,
    (hp.exterior_at hv hx 0).trans hh,(hp.exterior_at hv hx 1).trans hh,
    Set.disjoint_left.mpr fun _ hy hz => hp.apart hy hz rfl⟩

private theorem transport_support (Δ : ℝ) (x : Point 2) (hr : 0 < r) (f : RealTest) :
    tsupport ⇑(transport Δ x r f) ⊆ (fun y => r • y + x) ⁻¹' tsupport ⇑f := by
  have ht : Continuous (fun y : Point 2 => r • y + x) := by fun_prop
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage ht)
  intro y hy
  apply subset_tsupport
  intro he
  exact hy (by rw [transport_apply Δ x hr,he,mul_zero])

theorem Remote.unit (h : Remote x r f g) (Δ : ℝ) (hr : 0 < r) :
    Exterior 1 (transport Δ x r f) (transport Δ x r g) := by
  have hf := transport_outside Δ hr h.compact_f h.outside_f
  have hg := transport_outside Δ hr h.compact_g h.outside_g
  have hn := (inv_pos.mpr (Real.rpow_pos_of_pos hr (Δ-3))).le
  refine ⟨hf.1,hg.1,fun y => ?_,fun y => ?_,hf.2,hg.2,?_⟩
  · rw [transport_apply Δ x hr]
    exact mul_nonneg hn (h.nonneg_f _)
  · rw [transport_apply Δ x hr]
    exact mul_nonneg hn (h.nonneg_g _)
  exact Set.disjoint_left.mpr fun _ hy hz => Set.disjoint_left.mp h.disjoint
    (transport_support Δ x hr f hy) (transport_support Δ x hr g hz)

def UnitPair (hm : Magnetic μ Δ) (Q : Native.Shape hμ) (S : Ward.Reading) (c : ℝ) : Prop :=
  ∀ (f g : RealTest) (he : Exterior 1 f g) (A : Tensor), A.IsSymm →
    S 2 (fun y => Bump.φ 1 y • A) ![f,g] =
      c^2 * Q.eval A ⟨hm.vector f g,he.local hm⟩

def PairSimilarity (Δ : ℝ) (S : Ward.Reading) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : Point 2) (f g : RealTest), Remote x r f g →
    ∀ A : Tensor, A.IsSymm →
      S 2 (Bump.tensor r x A) ![f,g] =
        (r^3)⁻¹ * S 2 (fun y => Bump.φ 1 y • A) ![transport Δ x r f,transport Δ x r g]

/-- The local Ward test has no arbitrary number of magnetic slots, trace
test, general vector field or overlapping-support requirement. -/
def SeparatedWard (η : FieldLaw) (S : Ward.Reading) : Prop :=
  ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
    Pair R f g → Velocity R v → S 2 (strain v) ![f,g] = Ward.response η 0 v ![f,g]

theorem separated_of_translation {η : FieldLaw} (h : Ward.IsTranslation η S) :
    SeparatedWard η S := fun hp hv => h _ _ hp.compact _ hv.compact

theorem separated_of_ward {η : FieldLaw} {T : StressInsertion}
    (h : HasWardIdentity η Δ T) : SeparatedWard η T.smeared := by
  intro R f g v hp hv
  rw [h 2 _ hp.compact _ hv.compact,hp.response hv]
  exact hp.response hv η Δ

theorem scaled_pair (hcf : IsConformalField μ Δ) (Q : Native.Shape hμ)
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (hr : 0 < r) (he : Remote x r f g) (A : Tensor) (hA : A.IsSymm) :
    S 2 (Bump.tensor r x A) ![f,g] =
      c^2 * ⟪shiftLp hμ x (shrink hcf Q.window r A),
        (Magnetic.of_tangent hμ hcf).vector f g⟫ := by
  let hm := Magnetic.of_tangent hμ hcf
  have hg := hm.vector_local he.compact_f he.compact_g he.outside_f he.outside_g
  have ht := he.unit Δ hr
  have hp : Q.eval A ⟨hm.vector (transport Δ x r f) (transport Δ x r g),ht.local hm⟩ =
      Q.readAt hcf.1 A hr hg :=
    congrArg (Q.eval A) (Subtype.ext (transport_vector hμ hm x r f g).symm)
  rw [hs r hr x f g he A hA,hu _ _ ht A hA,hp,Q.readAt_scale hcf A hr hg,
    shrink_apply,map_smul,real_inner_smul_left,mul_left_comm]
  rfl

end StressTensor.Lower.Radial
end
