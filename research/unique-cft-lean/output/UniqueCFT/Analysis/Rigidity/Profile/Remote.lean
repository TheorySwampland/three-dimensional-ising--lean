module

public import UniqueCFT.Analysis.Rigidity.Profile.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed separated argument, all finite stencils eventually
avoid the clipped region. Consequently the weighted estimates apply
to the derivatives of the original, unmodified kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b Q p : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {L : ℝ} {x : Point ι}

theorem Stable.clip_away (hs : Stable δ L) (hb : 2 ≤ b) (hx : x ∈ δ.region)
    (l : List ι) :
    ∀ᶠ n in atTop, diff l (normalized C (clipped δ f) n) (cell b n x) =
      diff l (normalized C f n) (cell b n x) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).atTop_mul_const
    (show 0 < δ.val x from hx)
  filter_upwards [ht.eventually (eventually_ge_atTop (1+L*((l.length:ℝ)+1)))] with n hn
  apply diff_agree
  intro y hy
  have hh : Band l.length (cell b n x) y := by
    intro i
    obtain ⟨hl,hu⟩ := hy i
    exact ⟨by omega,hu⟩
  have hu := hs.2 ((b:ℝ)^n • x) (realPoint y)
  rw [δ.scale _ (pow_pos (base_pos hb) _),dist_comm] at hu
  have hz : 1 ≤ δ.val (realPoint y) := by
    linarith only [hn,hu,mul_le_mul_of_nonneg_left (hh.distance hb) hs.1]
  rw [normalized,clipped,ite_eq_left hz]
  rfl

variable [CompleteSpace V]

theorem Scheme.weight_limit (h : Scheme b δ C f) (hs : Stable δ L) (Q p : ℕ) (l : List ι)
    (x : remote δ) :
    limUnder atTop ((mesh h.base (Subtype.val : remote δ → Point ι)).sample l
      (family δ C (clipped δ f) Q p) x) = weight δ Q p x.val • field b (normalized C f) l x.val := by
  have hx : x.val ∈ δ.region := zero_lt_one.trans_le (show 1 ≤ δ.val x.val from x.property)
  have ht := (h.regular.tendsto hx l).const_smul (weight δ Q p x.val)
  apply Tendsto.limUnder_eq
  apply ht.congr'
  filter_upwards [hs.clip_away (C := C) (f := f) h.base hx l] with n hn
  unfold Tower.sample scaled family read row
  simp only [mesh,diff_smul,hn,scaled]
  rw [smul_comm]

theorem Scheme.remote_bound (h : Scheme b δ C f) (hs : Stable δ L) :
    ∃ Q : ℕ, ∀ p i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point ι, 1 ≤ δ.val x →
      ‖field b (normalized C f) (List.replicate p i) x‖ ≤ K*size x^Q/(δ.val x)^p := by
  obtain ⟨Q,hQ⟩ := h.change
  obtain ⟨R,hR⟩ := h.pure
  let S := max Q R
  refine ⟨S,fun p i => ?_⟩
  have h₀ : Control δ S 0 f := (hR 0 i).mono (le_max_right _ _)
  have hc (q : ℕ) : Growth δ S q (drift b C (clipped δ f)) :=
    Control.clip_change h.base h₀ ((hQ q).mono (le_max_left _ _))
  have hd (q : ℕ) (j : ι) :
      Growth δ S q (diff (List.replicate q j) (clipped δ f)) := by
    simpa only [List.length_replicate] using
      Control.clip_diff hs (List.replicate q j) h₀ (by
        rw [List.length_replicate]
        exact (hR q j).mono (le_max_right _ _))
  obtain ⟨K,hK,hk⟩ := family_limit h.base hs i hc hd p
  refine ⟨K,hK,fun x hx => ?_⟩
  let z : remote δ := ⟨x,hx⟩
  have he := hk z
  rw [h.weight_limit hs,norm_smul_of_nonneg (weight_pos _ _ _).le,weight,div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos (size_pos _) _)] at he
  exact (le_div_iff₀' (pow_pos (zero_lt_one.trans_le hx) _)).mpr he

end UniqueCFT.Rigidity.Profile
end
