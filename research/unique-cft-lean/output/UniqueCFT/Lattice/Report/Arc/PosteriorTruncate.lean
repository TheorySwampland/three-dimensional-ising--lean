module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRate
public import UniqueCFT.Lattice.Report.Arc.Posterior
import UniqueCFT.Lattice.Report.ReverseLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading term only uses the scalar screening estimate.
For each positive-order inner term, freeze the exterior beyond
twice the fine radius. This permits a lower-order uniform increment
estimate for the outer term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical

variable {Y : Type} {M K n : ℕ} {F G : Row Y}

def modulus (G : Row Y) (n : ℕ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k m : ℕ, 64*(m+1) ≤ k →
    ∀ (x e e' : Site → Y), (∀ i ∈ box (2*size n k), e i = e' i) →
      ∀ f, Reads (box m) f → (∀ y, |f y| ≤ 1) →
        (1+(k:ℝ))^p * |G k x e f - G k x e' f| ≤ C

def constantBox (a : Y) (G : Row Y) : Row Y := fun k x _ => G k x (fun _ => a)

def trim (a : Y) (n : ℕ) (G : Row Y) : Row Y :=
  fun k x e => G k x (cut a (2*size n k) e)

def width (n M : ℕ) := M * (4*(n+1))

theorem width_pos (n : ℕ) (hM : 0 < M) : 0 < width n M := by unfold width; positivity

theorem inner_le {j : ℕ} (hM : 0 < M) (hj : width n M ≤ j) :
    M*(2*size n (j/width n M)+1) ≤ j := by
  let k := j/width n M
  have hk : 1 ≤ k := Nat.div_pos hj (width_pos _ hM)
  have hr : 2*size n k + 1 ≤ 4*(n+1)*k := by
    have hn : n ≤ n*k := Nat.le_mul_of_pos_right _ hk
    rw [size, Nat.mul_assoc,Nat.add_mul,one_mul]
    omega
  refine (Nat.mul_le_mul_left M hr).trans ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_div_le j _

theorem negligible.leading (a : Y) (hK : 0 < K) (hF : growth F)
    (hs : ∀ j x e e' c, diff F j x e e' (fun _ => c) = 0)
    (hg : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k m : ℕ, 64*(m+1) ≤ k →
      ∀ (x e e' : Site → Y) (f : (Site → Y) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(k:ℝ))^p * |G k x e f - G k x e' f| ≤ C) :
    negligible (K*64) (transfer K F G) := by
  apply negligible.lift_error (G := G - constantBox a G) hK hF
  · intro p
    obtain ⟨C,hC,hc⟩ := hg p
    exact ⟨C,hC,fun k m hk x e f hf hb => hc k m hk x e (fun _ => a) f hf hb⟩
  intro j x e e' f
  rw [transfer,transfer]
  change _ = diff F j x e e' ((fun v => G (j/K) x v f) - fun _ => G (j/K) x (fun _ => a) f)
  rw [map_sub,hs,sub_zero]

theorem negligible.rest (a : Y) (hM : 0 < M) (hF : Decays M F) (hg : growth G) :
    negligible (width n M*64) (transfer (width n M) F (trim a n G)) := by
  obtain ⟨d,D,hD,hd⟩ := hg
  intro p
  obtain ⟨C,hC,hc⟩ := hF (p+d)
  refine ⟨(D+1)*C,by positivity,fun j m hj x e e' f _ hb => ?_⟩
  let k := j / width n M
  let r := 2*size n k
  let g := fun v => G k x (cut a r v) f
  have h₀ : width n M ≤ j := (Nat.le_mul_of_pos_right _ (by decide : 0 < 64)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans hj)
  have hk : M*(r+1) ≤ j := inner_le hM h₀
  have hgr : Reads (box r) g := cut_reads a r (fun v => G k x v f)
  let L := (D+1)*(1+(j:ℝ))^d
  have hL : 0 < L := by unfold L; positivity
  have hgb (v) : |g v| ≤ L :=
    (hd k x (cut a r v) f hb).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr
        (show k ≤ j from Nat.div_le_self _ _)) 1) _) (by positivity) (by positivity))
  have he := hc j r hk x e e' (L⁻¹ • g)
    (fun _ _ he => congrArg (L⁻¹ * ·) (hgr _ _ he))
    (fun y => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL),inv_mul_le_iff₀ hL,mul_one]
      exact hgb y)
  change (1+(j:ℝ))^(p+d) * |diff F j x e e' (L⁻¹ • g)| ≤ C at he
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL),mul_left_comm,
    inv_mul_le_iff₀ hL,pow_add] at he
  change (1+(j:ℝ))^p * |diff F j x e e' g| ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (1+(j:ℝ))^d by positivity)
  unfold L at he
  convert he using 1 <;> ring

theorem negligible.inner (a : Y) (hM : 0 < M) (hF : Decays M F)
    (hf : growth F) (hg : growth G) (h : modulus G n) :
    negligible (width n M*64) (transfer (width n M) F G) := by
  let H := trim a n G
  have he : transfer (width n M) F G =
      transfer (width n M) F (G-H) + transfer (width n M) F H := by
    funext j x e e' f
    simp only [transfer,Pi.add_apply,Pi.sub_apply,LinearMap.sub_apply]
    let k := j/width n M
    change _ = diff F j x e e' ((fun v => G k x v f) - fun v => H k x v f) + _
    rw [map_sub,sub_add_cancel]
  rw [he]
  refine negligible.add (negligible.lift_error (G := G-H) (width_pos n hM) hf ?_
    (fun _ _ _ _ _ => rfl)) (negligible.rest a hM hF hg)
  intro p
  obtain ⟨C,hC,hc⟩ := h p
  refine ⟨C,hC,fun k m hk x v f hh hb => ?_⟩
  exact hc k m hk x v (cut a (2*size n k) v)
    (fun _ hi => (cut_box a _ v hi).symm) f hh hb

end UniqueCFT.Report.Arc.Posterior
end

