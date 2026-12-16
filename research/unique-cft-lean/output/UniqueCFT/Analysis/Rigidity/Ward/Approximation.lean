module

public import UniqueCFT.Analysis.Rigidity.Ward.OrbitLimit
import Mathlib.Tactic.Abel

/-! The coefficient derivative is approximated by a regulated
integral and slots carrying the cutoff-dependent connection. Its
orbital derivative equals its own Ward drive up to the boundary
defect of the lower-order kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff separation place)
open Real (exp log)
open Filter
open scoped Topology

def logRadius (r : ℝ) (n : ℕ) : ℝ := n * log r

theorem exp_logRadius {r : ℝ} (hr : 0 < r) (n : ℕ) : exp (logRadius r n) = r^n := by
  rw [logRadius,Real.exp_natCast_mul,Real.exp_log hr]

theorem logRadius_succ (r : ℝ) (n : ℕ) : logRadius r (n+1) = logRadius r n + log r := by
  rw [logRadius,logRadius,Nat.cast_succ,add_mul,one_mul]

variable {ι E F W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p Q : E →L[ℝ] F} {G : Kernel ι F W} {K : Kernel (Option ι) F W}
    {χ : Position → ℝ} {R r : ℝ} {w : F}
    {Y : Velocity} {X : ℝ → Config ι} {t : ℝ}

def approximation (χ : Position → ℝ) (r : ℝ) (p Q : E →L[ℝ] F)
    (J : ℝ → F →L[ℝ] F) (G : Kernel ι F W) (K : Kernel (Option ι) F W)
    (w : F) (n : ℕ) : Kernel ι E W :=
  response p Q G (corrected χ J G K w (logRadius r n))

variable [Nontrivial ι]

theorem Flux.approximation_deriv (h : Flux D J S)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (hk : WardLaw D K) (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hK : RegularKernel K) (ht : TailKernel K) (hχ : Cutoff χ R)
    (hr : 0 < r) {n : ℕ} (he : (R+1)*r^n < (separation ι).val (X t))
    (hw : D w = 0) (hx : ∀ᶠ u in 𝓝 t, HasDerivAt X (Y.motion (X u)) u)
    (hg : Slots G (X t)) (hG : Holds Y D G (X t))
    (hd : ∀ v, DifferentiableAt ℝ (fun z => G z v) (X t)) (v : ι → E) :
    HasDerivAt (fun u => approximation χ r p Q J G K w n (X u) v)
      (drive Y A (approximation χ r p Q J G K w n) (X t) v -
        defect Y χ D S G K w (logRadius r n) (X t) (p ∘ v)) t := by
  have hi := h.corrected_deriv hk hl hK ht hχ hχ (logRadius r n)
    (by rwa [exp_logRadius hr]) hw hx hg hG hd (p ∘ v)
  have ha := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    hG.along hd hx.self_of_nhds (insert p Q v i))
  refine (hi.add ha).congr_deriv ?_
  rw [approximation,hg.drive_response hp hq]
  abel

theorem separation_eventually {T : Set (Config ι)} (hT : IsCompact T)
    (hδ : T ⊆ (separation ι).region) (R : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, (R+1)*r^n < (separation ι).val x := by
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨x,hx,hm⟩ := hT.exists_isMinOn hne (separation ι).continuous.continuousOn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul (R+1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (separation ι).val x from hδ hx))]
    with n hn y hy
  exact hn.trans_le (hm hy)

end UniqueCFT.Rigidity.Ward
end
