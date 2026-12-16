module

public import UniqueCFT.Lattice.Collar.StateSeam
public import UniqueCFT.Lattice.Collar.Expand
public import UniqueCFT.Lattice.Collar.Levels
public import UniqueCFT.Lattice.Loop.ContactPortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single dilation makes every selected quantum window grow
strictly. The sign boundary is swallowed by a contact pad. When
there are no pads in the chosen state, every retained portion already
has a strictly positive transverse coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep.Curve Set Metric

variable {r t u ρ σ a b c : ℝ} {p : LineCut} {z : ℂ}
    {s : LineCut.State} {i : Bool} {E : Set ℂ}

theorem Radial.source (h : Radial p r t u ρ) (H : p.Bend a b)
    (ho : IsOpen (p.U ∪ p.V ∪ p.B)) (he : OffSeam (p.U ∪ p.V ∪ p.B) E)
    (hz : z ∈ closure (s.area (p.flex H).gate.inner)) :
    (s.joint = true ∧ z ∈ closure (pair r t u ρ)) ∨
    ∃ i, z ∈ closure E ∧ r-ρ ≤ ‖z‖ ∧ (s.part i).broad a b (orient i (across t u z)) := by
  have hs (i : Bool) (hv : z ∈ closure ((s.part i).area (p.flex H).gate.inner i)) :
      z ∈ closure E ∧ r-ρ ≤ ‖z‖ ∧ (s.part i).broad a b (orient i (across t u z)) := by
    have hi : (s.part i).area (p.flex H).gate.inner i ⊆
        (p.U ∪ p.V ∪ p.B) \ closedBall (0:ℂ) (r-ρ) :=
      fun _ hy => h.support_outside (interior_subset (H.broad hy).1)
    refine ⟨he.closure_le ho (closure_mono (hi.trans sdiff_subset) hv),?_,?_⟩
    · apply closure_minimal _ (isClosed_le continuous_const continuous_norm) hv
      intro w hw
      exact (not_le.mp (by simpa only [mem_closedBall,dist_zero_right] using (hi hw).2)).le
    have hh := (H.area_upper hv).2
    rwa [LineCut.coord,h.x] at hh
  rw [LineCut.State.area,closure_union,closure_union] at hz
  rcases hz with (hj|hl)|hr
  · split at hj
    · next he' =>
        have ht : (p.flex H).gate.inner.joint = pair r t u ρ := h.inner_joint
        exact .inl ⟨he',ht ▸ hj⟩
    simp at hj
  · exact .inr ⟨false,hs false hl⟩
  exact .inr ⟨true,hs true hr⟩

theorem joint_of_zero (hs : s.Fits) (hb : 0 < b) (hx : (s.part i).broad a b 0) :
    s.joint = true := by
  rcases hs with he|he
  · exact he
  rcases he i with hh|hh
  · rw [hh] at hx
    exact (show False from hx.2).elim
  rw [hh] at hx
  exact (hb.not_ge hx.2).elim

theorem strict_accept {x : ℝ} {j : LineCut.Portion} (hx : j.strict a b x) :
    0 < x ∧ accepts j a b x := by
  cases j <;> exact hx

theorem Radial.grow (h : Radial p r t u ρ) (g : Sector t u) (hs : s.Fits)
    (ha : 0 < a) (hr : 2*a < r) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a) (hlt : ρ < σ)
    (H : p.Bend (lowCut ρ) (highCut a ρ))
    (ho : IsOpen (p.U ∪ p.V ∪ p.B)) (he : OffSeam (p.U ∪ p.V ∪ p.B) E)
    (hd : ∀ k ∈ Ioo (0:ℝ) 1, ∀ w ∈ closure E, k • w ∈ E)
    (hx : ∀ w ∈ E, across t u w = 0 → ‖w‖ < r)
    (hz : z ∈ closure (s.area (p.flex H).gate.inner)) :
    ((r+ρ)/(r+σ)) • z ∈ stateArea r t u σ (lowCut σ) (highCut a σ) E s := by
  have hp := ha.trans_le hρ.1
  have hq := hp.trans hlt
  have hn : σ < r := by linarith only [ha,hr,hσ.2]
  have hr' := hq.trans hn
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by positivity) (by positivity),(div_lt_one (by positivity)).mpr
      (add_lt_add_right hlt _)⟩
  have hm : r-σ < k*(r-ρ) := by
    unfold k
    field_simp
    nlinarith only [hlt,hp]
  change k • z ∈ _
  rw [stateArea_iff]
  rcases h.source H ho he hz with ⟨hj,hj'⟩|⟨i,hy,hrz,ht⟩
  · rw [pair,closure_union] at hj'
    exact .inl ⟨hj,hj'.elim (fun h' => .inl (g.pad_dilate hp (hlt.trans hn) hk hm h'))
      (fun h' => .inr (g.pad_dilate hp (hlt.trans hn) hk hm h'))⟩
  have hs' := hd _ hk z hy
  have hw : r-σ < ‖k • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
    exact hm.trans_le (mul_le_mul_of_nonneg_left hrz hk.1.le)
  rcases ht.1.eq_or_lt with heq|hi
  · rw [← heq] at ht
    have hz' : across t u (k • z) = 0 := by
      have he' : across t u z = 0 := by
        cases i <;> simpa [orient] using heq.symm
      rw [across_dilate hk.1,he',mul_zero]
    have ht' : 0 < highCut a ρ := by unfold highCut; linarith only [ha,hρ.2]
    exact .inl ⟨joint_of_zero hs ht' ht,g.shell_axis hn hw (hx _ hs' hz') hz'⟩
  obtain ⟨hl,hu⟩ := levels_order hr' ha hρ hσ hlt
  refine .inr ⟨i,⟨hs',by rwa [mem_closedBall,dist_zero_right,not_le]⟩,?_⟩
  rw [mem_ofPred_eq,orient_dilate hk.1]
  exact strict_accept (ht.strict (mul_pos hk.1 hi)
    (fun h' => (mul_le_mul_of_nonneg_left h' hk.1.le).trans_lt hl)
    (fun h' => hu.trans_le (mul_le_mul_of_nonneg_left h' hk.1.le)))

end UniqueCFT.Geometry.Collar.Band
end
