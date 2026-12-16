module

public import UniqueCFT.Lattice.Report.Null.LeadingLayer
import Mathlib.Tactic.Abel

/-! Descending from a finite order of translation differences.
At each positive order it suffices to exclude the parity-compatible
resonant readout on the corresponding real radial level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E H K N : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] [AddCommGroup K] [Module A K] [AddCommGroup N] [Module A N]
    {B : Base A} {D : Mode A E N K} {T R S I : Module.End A E}
    {M : Submodule A E} {k b : ℕ} {L : E →ₗ[A] H} {C : Module.End A H} {c : A}

def NoLeading (B : Base A) (M : Submodule A E) (R S I : Module.End A E)
    (c : A) (k : ℕ) (H : Type) [AddCommGroup H] [Module A H] : Prop :=
  ∀ (Y : E →ₗ[A] H) (F : Module.End A H), B.Small 1 (F-c • LinearMap.id) →
    (∀ x, Y (R x) = F (Y x)) → (∀ x ∈ M, Y x = 0) →
      (∀ x, Y (S x) = Y x) → (∀ x, Y (I x) = (-1:A)^k • Y x) → Y = 0

theorem noLeading_of_parity (P : System B D) (hR : R = P.R)
    (hM : LinearMap.range P.σ ≤ M) (hc : c = D.value)
    {U J : Module.End A K}
    (hsu : ∀ y, S (D.U y) = D.U (U y)) (hiu : ∀ y, I (D.U y) = D.U (J y))
    (hp : ∀ y, (1+(-1:A)^k • J : Module.End A K) ((1+U) y) = 0) :
    NoLeading B M R S I c k H := by
  subst c R
  intro Y F hf hr hn hs hi
  exact P.erase_intertwiner hf hr (fun n => hn _ (hM ⟨n,rfl⟩))
    (erase_parity hs hi hsu hiu hp)

omit [Algebra ℝ A] in
theorem leading_null (ht : ∀ x ∈ M, T x ∈ M) (hn : ∀ x ∈ M, L x = 0)
    (k : ℕ) : ∀ x ∈ M, leading T L k x = 0 := by
  intro x hx
  apply hn
  induction k with
  | zero => rw [pow_zero,one_apply_eq_self]; exact hx
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self]
    exact M.sub_mem (ht _ ih) ih

omit [Algebra ℝ A] in
theorem leading_coarse_mod (hz : ∀ x, leading T L (k+1) x = 0)
    (ht : ∀ x ∈ M, T x ∈ M) (hn : ∀ x ∈ M, L x = 0)
    (hr : ∀ x, T (R x)-R ((T^b) x) ∈ M)
    (hl : ∀ x, L (R x) = C (L x)) (x : E) :
    leading T L k (R x) = (b:A)^k • C (leading T L k x) := by
  have h (j : ℕ) : ((T-1)^j) (R x) - R (((T^b-1)^j) x) ∈ M := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self,sub_self]; exact M.zero_mem
    | succ j ih =>
      have he := M.add_mem (M.sub_mem (ht _ ih) ih) (hr (((T^b-1)^j) x))
      rw [map_sub T] at he
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.sub_apply,
        LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,map_sub]
      convert he using 1
      abel
  have he := hn _ (h k)
  rw [map_sub,sub_eq_zero,hl,← leading_apply,← leading_apply,leading_power hz,map_smul] at he
  exact he

theorem leading_invariant (hC : B.Small 1 (C-c • LinearMap.id))
    (hl : ∀ x, L (R x) = C (L x)) (hn : ∀ x ∈ M, L x = 0)
    (ht : ∀ x ∈ M, T x ∈ M) (hr : ∀ x, T (R x)-R ((T^b) x) ∈ M)
    (hs : ∀ x, T (S x) = S (T x)) (hi : ∀ x, T (I (T x)) = I x)
    (hls : ∀ x, L (S x) = L x) (hli : ∀ x, L (I x) = L x)
    (hp : ∀ k : ℕ, 0 < k → NoLeading B M R S I ((b:A)^k*c) k H)
    (hk : ∃ n : ℕ, ∀ x, L (((T-1)^n) x) = 0) : ∀ x, L (T x) = L x := by
  obtain ⟨n,hn'⟩ := hk
  change ∀ x, leading T L n x = 0 at hn'
  induction n with
  | zero =>
    have hh (x : E) : L x = 0 := hn' x
    intro x
    rw [hh,hh]
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact leading_shift hn'
    have hF : B.Small 1 ((b:A)^n • C - ((b:A)^n*c) • LinearMap.id) := by
      rw [mul_smul,← smul_sub]
      exact fun x => (B.layer H 1).smul_mem _ (hC x)
    have h := hp n (Nat.pos_of_ne_zero hz) (leading T L n) _ hF
      (leading_coarse_mod hn' ht hn hr hl) (leading_null ht hn n)
      (leading_spin hs hls) (leading_invert hn' hi hli)
    exact ih fun x => LinearMap.congr_fun h x

end UniqueCFT.Report.Null
end
