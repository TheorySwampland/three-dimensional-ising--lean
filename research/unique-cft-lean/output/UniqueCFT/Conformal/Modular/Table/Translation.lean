module

public import UniqueCFT.Conformal.Modular.Limit.Interior
public import UniqueCFT.Geometry.Wedge.Translation

/-! Translate the bounding sets and pull fixed tests back by the
inverse translation. Convergence on the vacuum follows directly from
strong continuity of the representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Filter Set
open scoped Topology

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : Translation H}

/-- A translation as a surjective linear isometry. -/
def translation (T : Translation H) (a : Point) : Motion H where
  toLinearEquiv := {
    (T.op a).toLinearMap with
    invFun := T.op (-a)
    left_inv := fun x => by
      change (T.op (-a) * T.op a) x = x
      rw [T.neg_mul]
      rfl
    right_inv := fun x => by
      change (T.op a * T.op (-a)) x = x
      rw [T.mul_neg]
      rfl }
  norm_map' := fun x => by
    change ‖T.op a x‖ = ‖x‖
    simpa only [map_zero, dist_zero_right] using (T.iso a).dist_eq x 0

variable [CompleteSpace H] {N : Net H} {B : κ → VonNeumannAlgebra H}
    {M : VonNeumannAlgebra H} {A : ℕ → Set Point} {d : ℕ → Point}

theorem act_selfAdjoint {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) (a : Point) :
    IsSelfAdjoint (T.act a x) := by
  change IsSelfAdjoint ((translation T a).conjStarAlgEquiv x)
  rw [IsSelfAdjoint, ← map_star, hx.star_eq]

theorem translate_eq (ht : T.Covariant N.alg) (a : Point) (S : Set Point) :
    conjugate (translation T a) (N.alg S) = N.alg ((fun p => p + a) '' S) := by
  have hs : shifted a ((fun p => p + a) '' S) = S := by
    ext p
    simp [shifted]
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_conjugate]
  change T.op (-a) * x * T.op a ∈ N.alg S ↔ _
  have he : T.act (-a) x = T.op (-a) * x * T.op a := by rw [Translation.act, neg_neg]
  rw [← he]
  conv_lhs => rw [← hs, ht]
  rw [T.act_add, add_neg_cancel]
  simp only [Translation.act, neg_zero, T.zero, one_mul, mul_one]

/-- Commutant recovery from a shrinking outer approximation. The
translation need only converge to the identity on individual vectors. -/
theorem upper_translation (Ω : H) (ht : T.Covariant N.alg) (hd : Tendsto d atTop (𝓝 0))
    (hb : IsGLB (Set.range B) M)
    (ho : ∀ j, ∀ᶠ n in atTop, N.alg ((fun p => p + d n) '' A n) ≤ B j) :
    localSpace M.commutant Ω ≤
      innerLimit (fun n => localSpace (N.alg (A n)).commutant Ω) atTop := by
  have hc := commutant_core hb ho
  apply hc.inner
  intro x hx hsa
  have hneg : Tendsto (fun n => -d n) atTop (𝓝 0) := by simpa using hd.neg
  refine ⟨_, T.tendsto_act hneg x Ω, ?_⟩
  have h : ∀ᶠ n in atTop, x ∈ (N.alg ((fun p => p + d n) '' A n)).commutant := hx
  filter_upwards [h] with n hn
  refine selfAdjoint_mem ?_ (act_selfAdjoint hsa _) Ω
  have he := ht.pull hn (d n)
  have hs : shifted (d n) ((fun p => p + d n) '' A n) = A n := by
    ext p
    simp [shifted]
  rwa [hs] at he

end UniqueCFT.Modular.Table
end
