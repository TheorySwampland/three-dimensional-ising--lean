module

public import UniqueCFT.Lattice.Signed.Replacement
public import UniqueCFT.Lattice.Signed.Support
public import UniqueCFT.Lattice.Signed.Combination

/-!
# Uniform minor decay from finite magnetic approximations

The accuracy is fixed before any field or list is selected. Each
auxiliary list is chosen only once on a common subsequence, after
which the fixed-window magnetic determinant is used finitely often.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing Filter IsingI.BoxHit QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {n m : ℕ → ℕ} {C δ ε : ℝ}

theorem Replaces.subsequence {A B : ℕ → Finset Site} {l r : ℝ}
    (h : Replaces ν p n A B l r δ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Replaces ν p (n ∘ k) A B l r δ := by
  obtain ⟨d,K,f,hK,hf,he⟩ := h
  exact ⟨d,K,f,hK,hf,hk.eventually he⟩

private theorem approximate (hs : SinhDeterminant ν)
    (he : 0 < ε) (hd : 0 < δ) (hu : δ ≤ 1) (hc : 64*C^2*δ ≤ ε/2)
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop)
    (hcost : ∀ᶠ j in atTop, ShellMix ν (n j) (m j) C (amplitude ν (n j) (m j)))
    (h₁ : Replaces ν p n inner outer 2 3 δ)
    (h₂ : Replaces ν p m outer inner (1/2) 1 δ) :
    ∀ᶠ j in atTop, UnitShellBound ν (n j) (m j) (ε * (density ν (m j) / density ν (n j))) := by
  obtain ⟨k,a,f,ha,hf,hl⟩ := h₁
  obtain ⟨l,b,g,hb,hg,hr⟩ := h₂
  have hdet := hs.combination p hf hg ha.le hb.le (half_pos he) hn hm
  filter_upwards [hdet,hl,hr,hcost,(amplitude_tendsto ν hn hm).eventually_le_const hd]
    with j hj hl' hr' hm' hd'
  have hn' := hm'.near
  have hfar : 0 < m j := (show 0 < 3*n j by positivity).trans_le hm'.room
  have left (F : SpinConfiguration → ℝ) (lf : SpinLocal (inner (n j)) F)
      (bf : ∀ σ, |F σ| ≤ 1) :
      ∃ x : Fin k → ℝ, (∀ i, |x i| ≤ a) ∧ Near ν (n j) δ F (sinhSum ν p (n j) f x) := by
    obtain ⟨x,hx,he⟩ := hl' _ lf.oddPart (oddPart_bounded bf) (oddPart_odd F)
    exact ⟨x,hx,lf,bf,near_sum ν p hn' hf x,he⟩
  have right (H : SpinConfiguration → ℝ) (lh : SpinLocal (outer (m j)) H)
      (bh : ∀ σ, |H σ| ≤ 1) :
      ∃ y : Fin l → ℝ, (∀ i, |y i| ≤ b) ∧ Far ν (m j) δ H (sinhSum ν p (m j) g y) := by
    obtain ⟨y,hy,he⟩ := hr' _ lh.oddPart (oddPart_bounded bh) (oddPart_odd H)
    exact ⟨y,hy,lh,bh,far_sum ν p hfar hg y,he⟩
  intro F G H J lf lg lh lj bf bg bh bj
  obtain ⟨x,hx,ux⟩ := left F lf bf
  obtain ⟨y,hy,uy⟩ := left G lg bg
  obtain ⟨z,hz,uz⟩ := right H lh bh
  obtain ⟨w,hw,uw⟩ := right J lj bj
  refine (hm'.replace_det hd' hu ux uy uz uw).trans ?_
  rw [amplitude_sq _ hn' hfar]
  exact (add_le_add (hj x y z w hx hy hz hw)
    (mul_le_mul_of_nonneg_right hc (div_nonneg (density_pos ν hfar).le (density_pos ν hn').le))).trans_eq
      (by ring)

/-- Any cofinal sequence of scale pairs admits a further sequence with
uniform control. In particular the constants chosen before taking a
subsequence apply to the original family. -/
theorem FiniteReadings.bounded (h : FiniteReadings ν p) (hs : SinhDeterminant ν) :
    BoundedShell ν := by
  intro ε he n m hn hm
  obtain ⟨C,hC,hcontrol⟩ := exists_shellMix ν
  let δ := min 1 ((ε/2)/(64*C^2))
  have hd : 0 < δ := by unfold δ; positivity
  have hc : 64*C^2*δ ≤ ε/2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  change ∀ᶠ j in atTop, UnitShellBound ν (n j) (m j) (ε * (density ν (m j) / density ν (n j)))
  by_contra nf
  choose u hu hbad using frequently_atTop.mp (not_eventually.mp nf)
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨v,hv,hv',_⟩ := h _ (hn.comp ht) δ hd
  obtain ⟨w,hw,_,hw'⟩ := h _ (((far_tendsto hn hm).comp ht).comp hv.tendsto_atTop) δ hd
  have hsub := (ht.comp hv.tendsto_atTop).comp hw.tendsto_atTop
  have ha := approximate hs he hd (min_le_left 1 _) hc (hn.comp hsub) (hm.comp hsub)
    (hsub.eventually (hcontrol n m hn hm)) (hv'.subsequence hw.tendsto_atTop) hw'
  obtain ⟨j,hj⟩ := ha.exists
  exact hbad (v (w j)) hj

end UniqueCFT.SignedPivot
end
