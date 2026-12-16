module

public import UniqueCFT.Analysis.Rigidity.Profile.Rapid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Polynomially bounded factors can be replaced simultaneously by
approximations of arbitrarily high accuracy. This is used both for
the channel inputs and for their external linear readouts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Filter

variable {J V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {l : Filter J} {H : J → ℝ} {f g : J → V}

def Rapid (l : Filter J) (H : J → ℝ) (f : J → V) : Prop :=
  ∀ p : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in l, ‖f j‖ ≤ K/(H j)^p

def Power (l : Filter J) (H : J → ℝ) (f : J → V) : Prop :=
  ∃ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in l, ‖f j‖ ≤ K*(H j)^q

theorem Rapid.sub (hf : Rapid l H f) (hg : Rapid l H g) :
    Rapid l H (fun j => f j - g j) := by
  intro p
  obtain ⟨C,hC,h₁⟩ := hf p
  obtain ⟨D,hD,h₂⟩ := hg p
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h₁,h₂] with j hj hk
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add hj hk)

theorem Rapid.sum {α : Type*} [Fintype α] (X : α → J → V)
    (h : ∀ a, Rapid l H (X a)) : Rapid l H (fun j => ∑ a, X a j) := by
  intro p
  choose K hK hu using fun a => h a p
  refine ⟨∑ a, K a,Finset.sum_nonneg fun a _ => hK a,?_⟩
  filter_upwards [eventually_all.mpr hu] with j hj
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (hj a).trans_eq (div_eq_mul_inv _ _))

theorem Power.transfer (hf : Power l H f) (hh : ∀ᶠ j in l, 1 ≤ H j)
    (hg : Rapid l H (fun j => g j - f j)) : Power l H g := by
  obtain ⟨q,K,hK,hu⟩ := hf
  obtain ⟨C,hC,hv⟩ := hg 0
  refine ⟨q,C+K,add_nonneg hC hK,?_⟩
  filter_upwards [hu,hv,hh] with j hj hk h₀
  rw [pow_zero,div_one] at hk
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (hk.trans (le_mul_of_one_le_right hC (one_le_pow₀ h₀))) hj)

variable [NormedSpace ℝ V] [NormedSpace ℝ W] {T U : J → W →L[ℝ] V} {u v : J → W}

private theorem power_cost {A B C D h : ℝ} {p q : ℕ} (hh : 0 < h)
    (hd : 0 ≤ D) (hb : B ≤ C/h^(p+q)) (hc : D ≤ A*h^q) (hp : 0 ≤ B) :
    B*D ≤ C*A/h^p := by
  calc
    _ ≤ C/h^(p+q)*(A*h^q) := mul_le_mul hb hc hd (hp.trans hb)
    _ = _ := by rw [pow_add]; field_simp

theorem rapid_pair (hh : ∀ᶠ j in l, 1 ≤ H j) (hU : Power l H U) (hv : Power l H v)
    (hT : Rapid l H (fun j => T j-U j)) (hu : Rapid l H (fun j => u j-v j)) :
    Rapid l H (fun j => T j (u j) - U j (v j)) := by
  obtain ⟨q,A,hA,ha⟩ := hv.transfer hh hu
  obtain ⟨r,B,hB,hb⟩ := hU
  intro p
  obtain ⟨C,hC,hc⟩ := hT (p+q)
  obtain ⟨D,hD,hd⟩ := hu (p+r)
  refine ⟨C*A+D*B,by positivity,?_⟩
  filter_upwards [ha,hb,hc,hd,hh] with j h₁ h₂ h₃ h₄ h₅
  have hp := zero_lt_one.trans_le h₅
  rw [show T j (u j) - U j (v j) = (T j - U j) (u j) + U j (u j-v j) by
    rw [sub_apply,map_sub,sub_add_sub_cancel],add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((T j - U j).le_opNorm _).trans (power_cost hp (norm_nonneg _) h₃ h₁ (norm_nonneg _))
  exact ((U j).le_opNorm _).trans ((mul_comm _ _).trans_le
    (power_cost hp (norm_nonneg _) h₄ h₂ (norm_nonneg _)))

end UniqueCFT.Rigidity.Profile.Short
end
