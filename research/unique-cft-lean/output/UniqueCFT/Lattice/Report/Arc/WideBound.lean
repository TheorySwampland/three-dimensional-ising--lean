module

public import UniqueCFT.Lattice.Report.Arc.WideFactor
import Mathlib.Tactic.Linarith

/-! The real posterior carries the whole mass of the unobserved
shell. Its nilpotent correction is polynomially bounded. We use
the existing coordinate algebra on functions constant in the
auxiliary exterior, since no exterior variation estimate is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

abbrev Environment (Y : Type) := (Site → Y) × (Site → Y) × (Site → Y)

abbrev Grid (n : ℕ) (Y A : Type) :=
  ∀ j : ℕ, (Site → Y) → (Site → Y) → Resampling.Word Y (size n j) → A

def Controlled (w : Weight) (g : Grid n Y A) :=
  Posterior.Component (n := 0) (Y := Environment Y) w
    (fun j x _ _ => g j (x 0).1 (x 0).2.1 (fun i => (x 0).2.2 i.val))

omit [Fintype Y] in
theorem component_iff (g : Grid n Y A) :
    Controlled w g ↔
      ∀ l : A →ₗ[ℝ] ℝ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ j x e z, |l (g j x e z)| ≤ C * (1+(j:ℝ))^d := by
  unfold Controlled
  constructor
  · intro h l
    obtain ⟨d,C,hC,hg⟩ := h l
    refine ⟨d,C,hC,fun j x e z => ?_⟩
    let y : Environment Y := (x,e,overwrite (box (size n j)) e z)
    have ht : (fun i : ↥(box (size n j)) => y.2.2 i.val) = z := by
      funext i
      simp [y,overwrite,i.property]
    exact ht ▸ (hg j (fun _ => y)).1 (fun _ => y) (fun _ => y)
  intro h l
  obtain ⟨d,C,hC,hg⟩ := h l
  refine ⟨d,C,hC,fun j x => ⟨fun _ _ => hg _ _ _ _,?_⟩⟩
  intro m _ _ _ _ _
  rw [sub_self,abs_zero]
  have hp := w.pos
  positivity

variable [FiniteDimensional ℝ A]

set_option maxHeartbeats 600000 in
theorem scaled_control : Controlled w (scaled w a q T) := by
  have ht : Controlled (n := n) w
      (fun j _ e z => Resampling.correction B w a q (size n j) e z) := by
    apply (component_iff _ _).mpr
    intro l
    obtain ⟨d,C,hC,hg⟩ := Resampling.correction_coordinates B w a q l
    refine ⟨d,C*(1+2*(n:ℝ))^d,by positivity,fun j _ e z => ?_⟩
    refine ((hg _).1 e z).trans ?_
    rw [mul_assoc,←mul_pow]
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have he : 1+size n j ≤ (1+2*n)*(1+j) := by
      unfold size
      nlinarith
    exact_mod_cast he
  have hp : Controlled w (fun j x _ z => product a T j x z) := by
    apply (component_iff _ _).mpr
    intro l
    let K := fun t : Response.Block.Table n Y × Y => Posterior.adjusted T t.1 t.2
    obtain ⟨C,hC,h⟩ := Posterior.bounded_product B K (fun t => Posterior.adjusted_one T _ _) l
    refine ⟨3*B.order,C*9^B.order,by positivity,fun j x _ z => ?_⟩
    exact (h (box j) (fun i => (panel n j a z i,x i))).trans
      (Posterior.count_growth hC B.order j)
  exact Posterior.Component.mul ht hp

set_option maxHeartbeats 600000 in
theorem average_control : Controlled (n := n) w (fun j x e _ => average w a q T j x e) := by
  apply (component_iff _ _).mpr
  intro l
  obtain ⟨d,C,hC,hg⟩ := (component_iff w _).mp (scaled_control w a q T) l
  refine ⟨d,C,hC,fun j x e _ => ?_⟩
  rw [average,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun z => probability w a q T j x e z * (C*(1+(j:ℝ))^d))
    fun z _ => ?_).trans_eq (by rw [← Finset.sum_mul,probability_total,one_mul])
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (probability_pos _ _ _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hg _ _ _ _) (probability_pos _ _ _ _ _ _ _ _).le

set_option maxHeartbeats 600000 in
theorem inverse_control : Controlled (n := n) w
    (fun j x e _ => scaleInverse w a q T j x e) := by
  have h := average_control w a q T
  exact Posterior.Component.sum (Y := Environment Y) (n := 0) (w := w) (Finset.range B.order)
    (F := fun i j x _ _ => (1 - average w a q T j (x 0).1 (x 0).2.1)^i)
    (fun i => (Posterior.Component.sub (Posterior.Component.constant w 1) h).pow i)

theorem estimate (l : A →ₗ[ℝ] ℝ) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) x e,
      ∑ z, |l (mass w a q T j x e z)| ≤ C*(1+(j:ℝ))^d := by
  have hs : Controlled w (fun j x e z => scaleInverse w a q T j x e * scaled w a q T j x e z) :=
    Posterior.Component.mul (inverse_control w a q T) (scaled_control w a q T)
  obtain ⟨d,C,hC,hg⟩ := (component_iff w _).mp hs l
  refine ⟨d,C,hC,fun j x e => ?_⟩
  refine (Finset.sum_le_sum (g := fun z => probability w a q T j x e z * (C*(1+(j:ℝ))^d))
    fun z _ => ?_).trans_eq (by rw [← Finset.sum_mul,probability_total,one_mul])
  rw [mass_scaled,map_smul,smul_eq_mul,abs_mul,abs_of_pos (probability_pos _ _ _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hg _ _ _ _) (probability_pos _ _ _ _ _ _ _ _).le

end UniqueCFT.Report.Arc.Wide
end

