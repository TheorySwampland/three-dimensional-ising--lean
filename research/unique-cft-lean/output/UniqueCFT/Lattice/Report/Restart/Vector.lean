module

public import UniqueCFT.Lattice.Report.Restart.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center every table at the desired outgoing mean. One part of the
comparison uses only the finite test vector and the independent
private variances. The other is a centered sign exchange. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTInfra.Foundation QFTModel.Ising3D Response Response.Block
open scoped Classical

variable {n : ℕ} {A : Type} [Fintype A]
    {F : TemperedField → ℝ} {S : Finset RealTest} {C : ℝ}

def atom (n : ℕ) (i : Index n) : TemperedField :=
  (BoundedContinuousFunction.evalCLM ℝ (latticePoint (n:ℝ)⁻¹ i.val)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)

theorem atom_apply (n : ℕ) (i : Index n) (f : RealTest) : atom n i f = weights n f i := rfl

def atoms (n : ℕ) (r : ℝ) (i : Index n) : TemperedField := r • atom n i

def massField (p : Index n → Law A) (H : A → ℝ) (r : ℝ) :=
  ∑ i, (p i).mean H • atoms n r i

def bridge (p q : Index n → Law A) (H : A → ℝ) (r : ℝ) (x : Table n A) :=
  massField q H r + ∑ i, drift p H (atoms n r) i x

theorem bridge_apply (p q : Index n → Law A) (H : A → ℝ) (r : ℝ) (x : Table n A) (f : RealTest) :
    bridge p q H r x f = r * bias q H (weights n f) +
      r * ((∑ i, weights n f i * H (x i)) - bias p H (weights n f)) := by
  simp only [bridge,massField,drift,atoms,add_apply,sum_apply,smul_apply,smul_eq_mul,
    atom_apply,bias,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bridge_self (p : Index n → Law A) (H : A → ℝ) (u : ℝ) (x : Table n A) :
    bridge p p H (u/(n:ℝ)^3) x = tableField n u H x := by
  ext f
  rw [bridge_apply,tableField_apply,U]
  unfold weights
  ring

theorem bridge_error (p q : Index n → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (u r : ℝ) (f : RealTest) :
    (Law.array p).mean (fun x =>
      ((tableField n u H x - bridge p q H r x) f)^2) ≤
      (u/(n:ℝ)^3-r)^2 * ((n:ℝ)^3 * (2*supBound f)^2) +
      (u/(n:ℝ)^3 * bias p H (weights n f) - r * bias q H (weights n f))^2 := by
  have he := table_error p (weights n f) H (fun i => weight_le n f i.val)
    (fun a => (hH a).le) (u/(n:ℝ)^3-r) (r*(bias q H (weights n f)-bias p H (weights n f)))
  change _ ≤ _ + ((u/(n:ℝ)^3-r) * bias p H (weights n f) - _)^2 at he
  rw [card_index, show (u/(n:ℝ)^3-r)*bias p H (weights n f) -
      r*(bias q H (weights n f)-bias p H (weights n f)) =
      u/(n:ℝ)^3 * bias p H (weights n f) - r*bias q H (weights n f) by ring] at he
  apply le_trans _ he
  apply Law.mean_mono
  intro x
  rw [sub_apply,tableField_apply,bridge_apply,U]
  unfold weights
  exact le_of_eq (by ring)

theorem Curve.bridge_error (hf : Curve F S C) (p q : Index n → Law A)
    (H : A → ℝ) (hH : ∀ a, |H a| = 1) (u r : ℝ) :
    ((Law.array p).mean (fun x => F (tableField n u H x)) -
      center p H (atoms n r) F (massField q H r))^2 ≤
      C^2 * S.card * ∑ f ∈ S, ((u/(n:ℝ)^3-r)^2 * ((n:ℝ)^3 * (2*supBound f)^2) +
      (u/(n:ℝ)^3 * bias p H (weights n f) - r * bias q H (weights n f))^2) := by
  unfold center
  rw [← Law.mean_sub,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) ((Law.array p).abs_mean_le _) 2).trans
  apply (mean_abs_sq _ _).trans
  have hu (x : Table n A) :
      (F (tableField n u H x) - F (bridge p q H r x))^2 ≤
      C^2 * S.card * ∑ f ∈ S, ((tableField n u H x - bridge p q H r x) f)^2 := by
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (hf.change _ _) 2).trans
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold readSize
    simpa only [sq_abs] using (sq_sum_le_card_mul_sum_sq
      (s := S) (f := fun f => |(tableField n u H x - bridge p q H r x) f|))
  apply ((Law.array p).mean_mono hu).trans
  rw [Law.mean_const_mul,Law.mean_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun f _ => Restart.bridge_error p q H hH u r f) (by positivity)

def probeMass (S : Finset RealTest) := ∑ f ∈ S, supBound f

theorem atom_bound (n : ℕ) (r : ℝ) (S : Finset RealTest) (i : Index n) :
    readSize S (atoms n r i) ≤ |r| * probeMass S := by
  rw [atoms,readSize_smul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => weight_le n f i.val) (abs_nonneg _)

theorem Curve.bridge_exchange (hf : Curve F S C) (p q : Index n → Law A)
    (H : A → ℝ) (hH : ∀ a, |H a| = 1) (v : ℝ) :
    (center p H (atoms n (v/(n:ℝ)^3)) F (massField q H (v/(n:ℝ)^3)) -
      (Law.array q).mean (fun x => F (tableField n v H x)))^2 ≤
      (2*C*(v/(n:ℝ)^3)^2 * (probeMass S)^2)^2 * (n:ℝ)^3 *
      ∑ i, ((p i).mean H-(q i).mean H)^2 := by
  let r := v/(n:ℝ)^3
  have he : center q H (atoms n r) F (massField q H r) =
      (Law.array q).mean (fun x => F (tableField n v H x)) :=
    congrArg (Law.array q).mean (funext fun x => congrArg F (bridge_self q H v x))
  rw [← he,← sq_abs]
  have hc := hf.nonneg
  have hu := hf.exchange p q H hH (atoms n r) (massField q H r)
  let D (i : Index n) := |(p i).mean H-(q i).mean H|
  have hb : ∑ i, 2*C*readSize S (atoms n r i)^2 * D i ≤
      2*C*r^2*(probeMass S)^2 * ∑ i, D i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (readSize_nonneg _ _)
      (atom_bound n r S i) 2) (by positivity : 0 ≤ 2*C)).trans_eq
    rw [mul_pow,sq_abs]
    ring
  apply (pow_le_pow_left₀ (abs_nonneg _) (hu.trans hb) 2).trans
  rw [mul_pow,mul_assoc _ ((n:ℝ)^3)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [D,sq_abs,Finset.card_univ,card_index] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := D))

end UniqueCFT.Report.Restart
end
