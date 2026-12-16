module

public import UniqueCFT.Analysis.Rigidity.Chain.Growing
public import UniqueCFT.Analysis.Rigidity.Chain.Transform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted charge still decreases when consecutive points
move slightly apart. The resulting bound returns to the original
Euclidean edge length by rescaling the modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ} {p q : ℕ → E} {h C K : ℝ}
    {S : Set E} {ω : Form E} {L : Length E}

private theorem improve {X Y P Q : ℝ} (hc : 0 < C) (hk : 0 < K) (hh : 0 < h) (hp : 0 < P)
    (hx : |X-Y| ≤ 4*h*C*K*P) (hq : Q ≤ (1-h/64)*P) :
    |X|-512*C*K*P < |Y|-512*C*K*Q := by
  have hb := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 512*C*K)
  linarith only [hb,(abs_sub_abs_le_abs_sub X Y).trans hx,
    (by positivity : 0 < h*C*K*P)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem expense_mul (D : ℝ) (g : E → E → ℝ) (p : ℕ → E) (n : ℕ) :
    expense (fun x y => D*g x y) p n = D*expense g p n := by
  rw [expense,expense,Finset.mul_sum]

theorem SizedStep.bound (s : SizedStep S v C L) (hc : 0 < C)
    (hs : IsCompact S) (hv : ∀ x ∈ S, 0 ≤ v x) (hv' : ContinuousOn v S)
    (hw : ContinuousOn ω S) (hz : ∀ x, v x = 0 → ω x = 0)
    (hσ : Modulus σ) (hσ' : Continuous σ) (g : RootGrowth σ) (hk : 0 < K)
    (ht : Triangles S v ω K σ) :
    Bound S v ω (512*C*K*L.factor) (fun t => σ (L.factor*t)) := by
  let D := 512*C*K
  let price := fun x y => D*L.cost v σ x y
  have hD : 0 < D := by unfold D; positivity
  have hprice : ContinuousOn (Function.uncurry price) (S ×ˢ S) := by
    have hv₁ := hv'.comp (continuous_fst.continuousOn (s := S ×ˢ S)) (fun _ h => h.1)
    have hv₂ := hv'.comp (continuous_snd.continuousOn (s := S ×ˢ S)) (fun _ h => h.2)
    have hd : ContinuousOn (fun z : E × E => L.value (z.2-z.1)) (S ×ˢ S) :=
      (L.continuous.comp (continuous_snd.sub continuous_fst)).continuousOn
    exact continuousOn_const.mul (((continuous_fst.norm.add continuous_snd.norm).continuousOn.mul
      ((hv₁.add hv₂).add (hσ'.comp_continuousOn hd))).mul hd)
  have hsum (p : ℕ → E) (n : ℕ) : expense price p n = D*expense (L.cost v σ) p n :=
    expense_mul _ _ _ _
  have hmain : ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
      |work ω p n| ≤ expense price p n := by
    apply bound_of_decrease hs hv' hw hprice
    intro n p hp h₀ hn he
    rw [hsum] at he
    have hp' (i : ℕ) (hi : i ≤ n) := hv _ (hp i hi)
    have hu : 0 ≤ expense (L.cost v σ) p n := Finset.sum_nonneg fun i hi =>
      L.cost_nonneg hσ (hp' _ (Finset.mem_range.mp hi).le) (hp' _ (Finset.mem_range.mp hi))
    have hpos : 0 < expense (L.cost v σ) p n :=
      (charge_pos hσ hp' hz ((mul_nonneg hD.le hu).trans_lt he)).trans_le
        (Finset.sum_le_sum fun i hi => L.cost_le hσ (hp' _ (Finset.mem_range.mp hi).le)
          (hp' _ (Finset.mem_range.mp hi)))
    obtain ⟨h,hh,h₁,hf⟩ := fine_eighth hc.le n p
    obtain ⟨q,a⟩ := s n p hp h hh h₁
    have hx (i : ℕ) (hi : i ≤ n) (hz' : v (p i) = 0) : v (q i) = 0 :=
      ((a.1 i hi).2.2.1.trans_eq hz').antisymm (hv _ (a.1 i hi).1)
    have hl := hx 0 (Nat.zero_le _) h₀
    have hr := hx n le_rfl hn
    have hb (i : ℕ) (hp : v (p i) = 0) (hq : v (q i) = 0) :
        edge ω (p i) (q i) = 0 := by simp [edge,hz _ hp,hz _ hq]
    refine ⟨q,fun i hi => (a.1 i hi).1,hl,hr,?_⟩
    rw [hsum,hsum]
    apply improve hc hk hh hpos
      (a.work_le hh.le h₁ hf hσ g hk.le hc.le hv hp ht (hb _ h₀ hl) (hb _ hn hr))
    rw [expense,expense,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hi => a.discount hh.le hσ g hv hp (Finset.mem_range.mp hi)
  intro n p hp h₀ hn
  refine (hmain n p hp h₀ hn).trans ?_
  rw [hsum,mul_assoc (512*C*K),Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
    L.cost_upper hσ (hv _ (hp i (Finset.mem_range.mp hi).le))
      (hv _ (hp _ (Finset.mem_range.mp hi)))) hD.le

end UniqueCFT.Rigidity.Chain
end
