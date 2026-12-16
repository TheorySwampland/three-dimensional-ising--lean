module

public import UniqueCFT.Conformal.Modular.Locality.Rotate
public import UniqueCFT.Lattice.Transfer.DiskProxy

/-! The two tilted samples only use positive-time bulk observables
on the indicated sides of their separating planes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Set Metric Coupling QFTInfra.Foundation QFTModel.Ising3D

def heightAt (e : Circle) (x : Point 2) : ℝ := height e ⟨x 1,x 2⟩

theorem heightAt_tick (e : Circle) (s : ℝ) (x : Point 2) :
    heightAt e (x + timeShiftVec 2 s) = heightAt e x := by
  simp [heightAt,timeShiftVec]

theorem leftTurn_local (e : Circle) (α : ℝ) :
    Measurable[localField positiveTime,localField {x | heightAt e x < α}] (leftTurn e α) := by
  let U := {x | heightAt e x < α}
  let T := (tilt e).motion ⁻¹' U
  have hm := ((tilt e).sample_local U).comp
    ((measurable_shift_local (timeShiftVec 2 (-α)) T).comp (timeMirror.sample_local _))
  refine hm.mono (localField_mono ?_) le_rfl
  intro y hy
  obtain ⟨w,hw,he⟩ := hy
  change height e ⟨(tilt e).motion w 1,(tilt e).motion w 2⟩ < α at hw
  rw [tilt_height] at hw
  have h := congrFun he 0
  simp [timeMirror_apply,timeShiftVec,QFTInfra.OsterwalderSchraderAxiom.timeReflection] at h
  change 0 < y 0
  linarith

theorem rightTurn_local (e : Circle) (β : ℝ) :
    Measurable[localField positiveTime,localField {x | β < heightAt e x}] (rightTurn e β) := by
  let U := {x | β < heightAt e x}
  have hm := ((tilt e).sample_local U).comp (measurable_shift_local (timeShiftVec 2 (-β)) _)
  refine hm.mono (localField_mono ?_) le_rfl
  rintro _ ⟨w,hw,rfl⟩
  change β < height e ⟨(tilt e).motion w 1,(tilt e).motion w 2⟩ at hw
  rw [tilt_height] at hw
  change 0 < w 0 + timeShiftVec 2 (-β) 0
  simpa [timeShiftVec,sub_eq_add_neg] using sub_pos.mpr hw

theorem tick_height (e : Circle) (s : ℝ) (Q : ℝ → Prop) :
    Measurable[localField {x | Q (heightAt e x)},localField {x | Q (heightAt e x)}] (tick s) := by
  refine (measurable_shift_local _ _).mono (localField_mono ?_) le_rfl
  rintro _ ⟨x,hx,rfl⟩
  change Q (heightAt e (x + timeShiftVec 2 s))
  rwa [heightAt_tick]

theorem height_dist (e : Circle) (z w : ℂ) : |height e z - height e w| ≤ dist z w := by
  unfold height
  rw [← Complex.sub_im,← mul_sub,dist_eq_norm]
  exact (Complex.abs_im_le_norm _).trans_eq (by simp)

theorem heightAt_dist (e : Circle) (x : Point 2) (z : ℂ) :
    |heightAt e x - height e z| ≤ 2 * dist x (planeLift z) := by
  apply (height_dist e ⟨x 1,x 2⟩ z).trans
  rw [dist_eq_norm,two_mul]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa [Real.dist_eq,planeLift] using
    add_le_add (dist_le_pi_dist x (planeLift z) 1) (dist_le_pi_dist x (planeLift z) 2)

theorem leftTurn_proxy (e : Circle) (o : ℂ) {r : ℝ} (hr : 0 < r) :
    Measurable[localField positiveTime,localField (UniqueCFT.Transfer.proxyBall o r)]
      (leftTurn e (height e o + 13*r)) := by
  refine (leftTurn_local e _).mono le_rfl (localField_mono ?_)
  intro x hx
  change heightAt e x < _
  have hd : dist x (planeLift o) < 6*r := mem_ball.mp hx
  linarith [(abs_le.mp (heightAt_dist e x o)).2]

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
