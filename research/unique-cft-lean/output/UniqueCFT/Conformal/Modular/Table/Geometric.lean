module

public import UniqueCFT.Conformal.Modular.Table.Ray
public import UniqueCFT.Conformal.Modular.Limit.Interior
public import UniqueCFT.Conformal.Modular.Limit.Plateau

/-! Geometric criteria for the unmodified corner and the passage from
compact plateaux to the full vertical translation. The modular actions
on the moving joined algebras have their canonical definition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Entropy.PulseWord.Algebra

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : VonNeumannAlgebra H} {P Q X : ℕ → VonNeumannAlgebra H}
    {B : κ → VonNeumannAlgebra H} {U V : ℕ → Motion H}

theorem actionFlow_continuous (h : Cyclic M Ω) (hc : Cyclic M.commutant Ω) :
    StronglyContinuous (actionFlow h hc) :=
  fun x => (motion_continuous (standard h hc) x).comp continuous_id.neg

/-- Two-sided geometric approximation gives the required strong limit
without identifying any of the moving algebras with a wedge. -/
theorem unmodified_limit (F : ∀ j, Frame Ω (P j) (Q j) (X j))
    (h : Cyclic M Ω) (hc : Cyclic M.commutant Ω)
    (hu : ToIdentity U atTop) (huΩ : ∀ j, U j Ω = Ω)
    (hv : ToIdentity V atTop) (hvΩ : ∀ j, V j Ω = Ω)
    (hi : CoreFor (eventual (fun j => conjugate (U j) (join (P j) (X j))) atTop) M)
    (hb : IsGLB (Set.range B) M)
    (ho : ∀ i, ∀ᶠ j in atTop, conjugate (V j) (join (P j) (X j)) ≤ B i)
    (t : ℝ) : StrongLimit (fun j => (F j).unmodified t) atTop (actionFlow h hc t) :=
  algebra_motion_limit h hc (fun j => (F j).right_cyclic) (fun j => (F j).right_cocyclic)
    (inner_of_conjugate hu huΩ (eventual_inner hi _))
    (upper_of_bounds hv hvΩ hb ho) (-t)

/-- The lower geometric approximation may be checked one open
neighborhood at a time in an additive net. -/
theorem unmodified_local (F : ∀ j, Frame Ω (P j) (Q j) (X j))
    {R : Set Point} {N : Net H} (h : Cyclic (N.alg R) Ω) (hc : Cyclic (N.alg R).commutant Ω)
    (hr : IsOpen R) (hi : LocalLower N R (fun j => join (P j) (X j)) atTop)
    (hv : ToIdentity V atTop) (hvΩ : ∀ j, V j Ω = Ω)
    (hb : IsGLB (Set.range B) (N.alg R))
    (ho : ∀ i, ∀ᶠ j in atTop, conjugate (V j) (join (P j) (X j)) ≤ B i)
    (t : ℝ) : StrongLimit (fun j => (F j).unmodified t) atTop (actionFlow h hc t) :=
  algebra_motion_limit h hc (fun j => (F j).right_cyclic) (fun j => (F j).right_cocyclic)
    (eventual_inner (hi.core hr) Ω) (upper_of_bounds hv hvΩ hb ho) (-t)

variable {S : System H} {A : Flow (Motion H)} {c : ℝ}

/-- The ray and all finite-matrix estimates are internal to this
criterion for covariance of the vertical translation. -/
theorem vertical (v : Vacuum S.modular.vacuum) (hr : Realized S.modular (S.net.cut 0))
    (D : CutData S) (hc : 0 < c) (ha : StronglyContinuous A)
    (hF : ∀ n, Nonempty (Family S A (plateau c n))) (s t : ℝ) :
    A s * S.weyl.vertical t = S.weyl.vertical (Real.exp s * t) * A s :=
  hr.vertical (μ := MeasureTheory.volume) D hc
    (fun n => (Classical.choice (hF n)).ray v hr
      (D.exact_bounded (plateau.continuous c n) (plateau.bounded hc.le n))) ha s t

end UniqueCFT.Modular.Table
end
