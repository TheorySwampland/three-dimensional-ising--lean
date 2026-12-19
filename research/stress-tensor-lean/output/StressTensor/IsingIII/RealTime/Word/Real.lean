module

public import StressTensor.IsingIII.RealTime.Word.Translation

/-! Identification of the real edge with the actual product of operators
on the common smooth domain, tested at translated Schwartz functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open QFTInfra.Foundation.Tube (forwardTube)

/-- The original unbounded actions composed on their invariant domain. -/
def product (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ)) : GNS.space R :=
  ((List.ofFn fun i => (P i).action (f i)).prod
    ⟨GNS.vacuum R, GNS.vector_smooth R Diamond.time []⟩).val

theorem product_zero (P : Fin 0 → PointMatrix R) (f : Fin 0 → 𝓢(Point 2, ℂ)) :
    product P f = GNS.vacuum R := rfl

theorem product_succ (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ)) :
    product P f = (P 0).field (f 0) (product (Fin.tail P) (Fin.tail f)) := by
  unfold product
  rw [List.ofFn_succ, List.prod_cons]
  rfl

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ)) (a : Config 2 n)

theorem vector_product : vector P f 0 = product P f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vector_succ, product_succ, Pi.zero_apply, Tube.Z_zero]
    exact congrArg ((P 0).field (f 0)) (ih (Fin.tail P) (Fin.tail f))

theorem product_smooth : Smooth R (product P f) := by
  rw [← vector_product]
  exact smooth P f (fun _ => Tube.closed_zero)

theorem product_bound (k : ℕ) : graphNorm k (product P f) ≤ size P f k := by
  rw [← vector_product]
  exact bound P f (fun _ => Tube.closed_zero) k

theorem real_vector (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    (a : Config 2 (n+1)) {z : Fin (n+1) → Tube.PointC}
    (hP : ∀ i, (P i).Spatial) (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin (n+1), ∀ hi : i.val+1 < n+1,
      z i = Tube.realPoint (a ⟨i.val+1, hi⟩ - a i)) :
    GNS.translation R (a 0) (vector P f z) =
      product P (fun i => (f i).compSubConstCLM ℂ (a i)) := by
  rw [← vector_product]
  exact translate_vector P f a (w := 0) hP hz (fun _ => Tube.closed_zero)
    (fun i hi => by rw [hg i hi, Pi.zero_apply, add_zero])

theorem real {z : Fin n → Tube.PointC}
    (hP : ∀ i, (P i).Spatial) (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
      z i = Tube.realPoint (a ⟨i.val+1, hi⟩ - a i)) :
    scalar P f z = ⟪GNS.vacuum R, product P (fun i => (f i).compSubConstCLM ℂ (a i))⟫_ℂ := by
  rw [← vector_product]
  exact translate_scalar P f a (w := 0) hP hz (fun _ => Tube.closed_zero)
    (fun i hi => by rw [hg i hi, Pi.zero_apply, add_zero])

theorem real_after {q : Tube.PointC} (hP : ∀ i, (P i).Spatial) (hq : q ∈ Tube.closed) :
    scalar P f (Tube.after q (fun i => Tube.realPoint (a i))) =
      ⟪GNS.vacuum R, product P (fun i => (f i).compSubConstCLM ℂ (a i))⟫_ℂ :=
  real P f a hP (Tube.after_real_closed hq a) (Tube.after_real q a)

theorem real_boundary {q : Tube.PointC} (hP : ∀ i, (P i).Spatial) (hq : q ∈ Tube.closed) :
    Tendsto (fun v => scalar P f (Tube.after q v))
      (𝓝[forwardTube 2 n] (fun i => Tube.realPoint (a i)))
      (𝓝 ⟪GNS.vacuum R, product P (fun i => (f i).compSubConstCLM ℂ (a i))⟫_ℂ) := by
  rw [← real_after P f a hP hq]
  exact ((innerSL ℂ (GNS.vacuum R)).continuous.tendsto _).comp (boundary_after P f hq a 0)

end StressTensor.IsingIII.RealTime.Word
end
