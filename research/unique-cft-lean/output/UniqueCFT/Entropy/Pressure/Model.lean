module

public import UniqueCFT.Entropy.WordTransfer
public import UniqueCFT.Entropy.FiniteChain.Score

/-! A finite detector can be represented on one fixed amplification
for all the algebras in a decreasing family. The joint vector is obtained
by a matrix exchange. The product vector uses the square roots of the
actual marginal probabilities in a diagonal chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification
open scoped InnerProductSpace

abbrev Aux (n : ℕ) (H : Type*) := Space (Fin n) H

abbrev Carrier (n : ℕ) (H : Type*) := Space (Fin n) (Aux n H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H} {n : ℕ} [NeZero n]

/-- The physical algebra acts identically on every auxiliary coordinate. -/
abbrev physical (n : ℕ) [NeZero n] (P : VonNeumannAlgebra H) :
    VonNeumannAlgebra (Carrier n H) := lift (Fin n) (lift (Fin n) P)

/-- The matrix algebra acts on the first index. -/
abbrev detector (n : ℕ) [NeZero n] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : VonNeumannAlgebra (Carrier n H) :=
  ancilla (Fin n) (Aux n H)

abbrev algebra (n : ℕ) [NeZero n] (P : VonNeumannAlgebra H) :
    VonNeumannAlgebra (Carrier n H) := ampli (Fin n) (lift (Fin n) P)

theorem detector_apart (n : ℕ) [NeZero n] (P : VonNeumannAlgebra H) :
    Apart (detector n H) (physical n P) :=
  (apart_ancilla _ _).symm

theorem algebra_mono {Q : VonNeumannAlgebra H} (n : ℕ) [NeZero n] (h : P ≤ Q) :
    algebra n P ≤ algebra n Q :=
  join_mono (lift_mono _ (lift_mono _ h)) le_rfl

variable (e : Chart F n)

/-- The same finite detector after adjoining the purification index. -/
def chart : Chart (lift (Fin n) F) n := e.trans (liftEquiv (Fin n) F)

/-- The actual joint state, independent of the choice of smaller cut. -/
def joint (Ω : H) : Carrier n H :=
  motion (swap (chart e)) (put 0 (put 0 Ω))

/-- The tensor product of the diagonal detector state and the original vacuum. -/
def reference (Ω : H) : Carrier n H :=
  WithLp.toLp 2 fun i => (Real.sqrt (e.spectrum.weights Ω i) : ℂ) • put i Ω

omit [NeZero n] in
theorem reference_apply (Ω : H) (i : Fin n) :
    reference e Ω i = (Real.sqrt (e.spectrum.weights Ω i) : ℂ) • put i Ω := rfl

theorem norm_joint (hΩ : ‖Ω‖ = 1) : ‖joint e Ω‖ = 1 := by
  rw [joint, LinearIsometryEquiv.norm_map, put_norm, put_norm, hΩ]

theorem joint_information (hΩ : ‖Ω‖ = 1) (hp : Apart P F) :
    mutualInfo (joint e Ω) (detector n H) (physical n P) = mutualInfo Ω F P := by
  have hv : ‖put (0 : Fin n) Ω‖ = 1 := by rw [put_norm, hΩ]
  exact (exchange_info 0 (chart e) hv (lift_apart _ hp)).trans
    (mutual_copy 0 hΩ F P).1

theorem joint_left (Ω : H) (A : Matrix (Fin n) (Fin n) ℂ) :
    expect (joint e Ω) (scalarBlocks (Aux n H) A) = expect Ω (e.rep A) := by
  let u := motion (swap (chart e))
  let w := put (0 : Fin n) (put (0 : Fin n) Ω)
  have he : scalarBlocks (Aux n H) A (u w) = u (diag (Fin n) (diag (Fin n) (e.rep A)) w) :=
    DFunLike.congr_fun (exchange_scalar (chart e) A) w
  change ⟪u w, scalarBlocks (Aux n H) A (u w)⟫_ℂ = _
  rw [he, u.inner_map_map]
  unfold w
  rw [diag_put, diag_put, inner_put_left, put_apply, ite_eq_left rfl,
    inner_put_left, put_apply, ite_eq_left rfl]
  rfl

theorem joint_right (Ω : H) {X : H →L[ℂ] H} (hx : X ∈ F.commutant) :
    expect (joint e Ω) (diag (Fin n) (diag (Fin n) X)) = expect Ω X := by
  let u := motion (swap (chart e))
  let w := put (0 : Fin n) (put (0 : Fin n) Ω)
  let b := diag (Fin n) (diag (Fin n) X)
  have hu := exchange_mem (chart e) le_rfl
  have hap : Apart (lift (Fin n) F) (lift (Fin n) F.commutant) :=
    lift_apart _ (by rw [Apart, VonNeumannAlgebra.commutant_commutant])
  have h := VonNeumannAlgebra.mem_commutant_iff.mp ((ampli_apart (Fin n) hap) hu)
    b (diag_mem _ (diag_mem _ hx))
  change ⟪u w, b (u w)⟫_ℂ = _
  rw [show b (u w) = u (b w) from DFunLike.congr_fun h w, u.inner_map_map]
  unfold b w
  rw [diag_put, diag_put, inner_put_left, put_apply, ite_eq_left rfl,
    inner_put_left, put_apply, ite_eq_left rfl]
  rfl

end UniqueCFT.Entropy.Pressure
end
