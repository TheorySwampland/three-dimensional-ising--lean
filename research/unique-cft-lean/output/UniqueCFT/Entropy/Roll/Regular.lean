module

public import UniqueCFT.Entropy.Roll.Charge

/-! Absolute continuity of the conditional charge at fixed lattice scale.
The symmetric difference is controlled by two thin shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set MeasureTheory
open scoped Interval

variable {S : Finset Site → ℝ} {M d r κ a b u s t : ℝ} {P A B : Set ℂ}

theorem read_dist (hm : SiteBound S M) (hp : Window P) (ha : Window A) (hb : Window B) :
    |reading S P A - reading S P B| ≤ 2*(volume.real (A \ B) + volume.real (B \ A))*M := by
  have hi := (abs_nonneg _).trans (hm 0 ∅)
  have hx : (A ∪ P) \ (B ∪ P) ⊆ A \ B := by
    intro z hz
    exact ⟨hz.1.resolve_right (fun h => hz.2 (Or.inr h)), fun h => hz.2 (Or.inl h)⟩
  have hy : (B ∪ P) \ (A ∪ P) ⊆ B \ A := by
    intro z hz
    exact ⟨hz.1.resolve_right (fun h => hz.2 (Or.inr h)), fun h => hz.2 (Or.inl h)⟩
  have he := (average_abs_sub_le hm (ha.union hp) (hb.union hp)).trans
    (mul_le_mul_of_nonneg_right (add_le_add
      (measureReal_mono hx (ha.sdiff hb).bounded.measure_lt_top.ne)
      (measureReal_mono hy (hb.sdiff ha).bounded.measure_lt_top.ne)) hi)
  rw [reading, reading, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (average_abs_sub_le hm ha hb) he).trans_eq (by ring))

theorem body_shells (hd : 0 < d) (hk : 0 ≤ κ) (hst : s ≤ t) (ht : t ≤ b) :
    let ρ := radius d r κ b t
    let x := (1+κ)*d*(t-s)
    body d r κ a b s \ body d r κ a b t ⊆
      ball (orbit d t) (ρ+x) \ ball (orbit d t) ρ ∧
    body d r κ a b t \ body d r κ a b s ⊆
      ball (orbit d s) (ρ+x) \ ball (orbit d s) ρ := by
  have he : radius d r κ b t + (1+κ)*d*(t-s) = radius d r κ b s + d*(t-s) := by
    unfold radius
    ring
  have hr : r ≤ radius d r κ b s := radius_ge hd hk (hst.trans ht)
  constructor
  · rintro z ⟨hz,hn⟩
    have hv := hz.resolve_left (fun hh => hn (Or.inl (mono le_rfl hst hh)))
    refine ⟨?_, fun hh => hn (Or.inr hh)⟩
    rw [mem_ball, he]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hv)
      (orbit_dist hd hst))
  rintro z ⟨hz,hn⟩
  refine ⟨?_, fun hh => hn (Or.inr (ball_subset_ball (radius_anti hd hk hst) hh))⟩
  rw [mem_ball, he]
  rcases hz with hz | hz
  · obtain ⟨θ, hθ, hw⟩ := mem.mp hz
    have hh : s ≤ θ :=
      le_of_not_gt fun hh => hn (Or.inl (mem.mpr ⟨θ, ⟨hθ.1, hh.le⟩, hw⟩))
    have hy := (orbit_dist hd hh).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hθ.2 s) hd.le)
    rw [dist_comm] at hy
    exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le (hw.trans_le hr) hy)
  have ht' := orbit_dist hd hst
  rw [dist_comm] at ht'
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le
    ((mem_ball.mp hz).trans_le (radius_anti hd hk hst)) ht')

theorem shell_volume {x y ρ R : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ R) (hx : 0 ≤ x) (hy : x ≤ y)
    {c : ℂ} (he : A ⊆ ball c (ρ+x) \ ball c ρ) :
    volume.real A ≤ π * x * (2*R+y) := by
  have hw := window_ball c (ρ+x)
  apply (measureReal_mono he (hw.sdiff (window_ball _ _)).bounded.measure_lt_top.ne).trans
  rw [measureReal_sdiff (ball_subset_ball (le_add_of_nonneg_right hx))
    measurableSet_ball hw.bounded.measure_lt_top.ne, area_ball _ (add_nonneg hρ hx), area_ball _ hρ]
  exact (show π * (ρ + x)^2 - π * ρ^2 = π * x * (2*ρ+x) by ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg pi_pos.le hx))

def lip (M d r κ b u : ℝ) :=
  4 * π * ((1+κ)*d) * (2*radius d r κ b u + (1+κ)*d*(b-u)) * M

theorem charge_dist (hm : SiteBound S M) (hw : Window P) (hd : 0 < d)
    (hr : 0 < r) (hk : 0 ≤ κ) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    dist (charge S P d r κ a b s) (charge S P d r κ a b t) ≤ lip M d r κ b u * dist s t := by
  have hi := (abs_nonneg _).trans (hm 0 ∅)
  have hp := mul_nonneg (add_nonneg zero_le_one hk) hd.le
  have hy := mul_le_mul_of_nonneg_left (sub_le_sub ht hs) hp
  have hx := mul_nonneg hp (sub_nonneg.mpr hst)
  have hu : 0 ≤ radius d r κ b t := hr.le.trans (radius_ge hd hk ht)
  have hv := radius_anti (r := r) (b := b) hd hk (hs.trans hst)
  obtain ⟨h₁, h₂⟩ := body_shells (r := r) (a := a) hd hk hst ht
  have hvol := add_le_add (shell_volume hu hv hx hy h₁) (shell_volume hu hv hx hy h₂)
  rw [charge, charge, Real.dist_eq, sub_sub_sub_cancel_right,
    dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
  apply (read_dist hm hw (body_window _ _ _ _ _ _) (body_window _ _ _ _ _ _)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by norm_num : (0:ℝ) ≤ 2)) hi).trans_eq
  unfold lip
  ring

theorem regular (hm : SiteBound S M) (hw : Window P) (hd : 0 < d)
    (hr : 0 < r) (hk : 0 ≤ κ) (hu : u ≤ b) :
    AbsolutelyContinuousOnInterval (charge S P d r κ a b) u b := by
  have hi := (abs_nonneg _).trans (hm 0 ∅)
  have hv : 0 ≤ radius d r κ b u := hr.le.trans (radius_ge hd hk hu)
  have hx := sub_nonneg.mpr hu
  have hk' : 0 ≤ lip M d r κ b u := by unfold lip; positivity
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨_, hk'⟩)
  rw [uIcc_of_le hu]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with h | h
  · exact charge_dist hm hw hd hr hk hs.1 h ht.2
  rw [dist_comm, dist_comm s]
  exact charge_dist hm hw hd hr hk ht.1 h hs.2

end UniqueCFT.Entropy.Sweep.Roll
end
