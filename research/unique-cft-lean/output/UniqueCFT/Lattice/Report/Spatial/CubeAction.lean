module

public import UniqueCFT.Lattice.Report.Spatial.CubeSpin
public import UniqueCFT.Lattice.Report.Spatial.Bump

/-! The signed permutation matrices give all 48 symmetries, including
the central inversion, on both the critical law and the test space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

open QFTInfra.Foundation QFTModel.Ising3D Coupling

theorem card : Fintype.card Cube = 48 := by
  let e : Cube ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool) :=
    ⟨fun a => (a.axis,a.reverse),fun a => ⟨a.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  rfl

def matrix (a : Cube) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = a.axis i then sign (a.reverse i) (1:ℝ) else 0

theorem orthogonal (a : Cube) : a.matrix.transpose * a.matrix = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,Finset.sum_eq_single_of_mem (a.axis.symm i)
    (Finset.mem_univ _)]
  · by_cases h : i = j
    · subst j
      cases hh : a.reverse (a.axis.symm i) <;> simp [matrix,sign,hh]
    simp [matrix,h,Ne.symm h]
  intro k _ hk
  have he : i ≠ a.axis k := fun hh => hk (a.axis.eq_symm_apply.mpr hh.symm)
  simp [matrix,he]

theorem matrix_mulVec (a : Cube) (x : Point 2) : a.matrix.mulVec x = a.act x := by
  funext i
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem (a.axis i) (Finset.mem_univ _)]
  · cases h : a.reverse i <;> simp [matrix,act,sign,h]
  intro j _ hj
  simp [matrix,hj]

def rigid (a : Cube) : Rigid := ⟨a.matrix,a.orthogonal,0⟩

theorem rigid_apply (a : Cube) (x : Point 2) : a.rigid.motion x = a.act x := by
  rw [Rigid.motion_apply]
  simp only [rigid,matrix_mulVec,add_zero]

def motion (a : Cube) : Motion where
  rigid := a.rigid
  site := a.site
  map_sub x y := by rw [rigid_apply,rigid_apply,rigid_apply,act_sub]
  map_smul c x := by rw [rigid_apply,rigid_apply,act_smul]
  point t i := by rw [rigid_apply,site_point]
  cell := a.cell

theorem negative_matrix : negative.matrix = -1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [matrix,negative,sign]
  simp [matrix,negative,h,Ne.symm h]

private theorem motion_eq {a b : Motion} (h : a.rigid = b.rigid) (hs : a.site = b.site) :
    a = b := by
  cases a
  cases b
  congr

private theorem rigid_eq {a b : Rigid} (h : a.Q = b.Q) (hs : a.shift = b.shift) : a = b := by
  cases a
  cases b
  congr

theorem motion_negative : negative.motion = inversion :=
  motion_eq (rigid_eq negative_matrix rfl) (Equiv.ext fun _ => rfl)

def action : Action Cube where
  motion := motion
  mul a b x := by
    change (a*b).rigid.motion x = a.rigid.motion (b.rigid.motion x)
    rw [rigid_apply,rigid_apply,rigid_apply,act_mul]
  one x := by
    change (1:Cube).rigid.motion x = x
    rw [rigid_apply,act_one]
  inv := ⟨negative,motion_negative⟩
  norm a x := by
    change ‖a.rigid.motion x‖ = ‖x‖
    rw [rigid_apply,norm]
  spin ν a _ _ h := a.spin ν h

theorem action_apply (a : Cube) (x : Point 2) :
    (action.motion a).rigid.motion x = a.act x := a.rigid_apply x

theorem action_site (a : Cube) : (action.motion a).site = a.site := rfl

end UniqueCFT.Report.Spatial.Cube
end
