module

public import StressTensor.IsingIII.Conservation.Contact.Torus

/-! # Cubic fillings with fixed exterior spins -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} {a : Point N}

/-- Place a cubic pattern at the specified point without altering the exterior. -/
def implant (a : Point N) (m : ℕ) (X : Path N) (η : ↥(cube m) → Bool) : Path N :=
  fun t p => Function.extend (fun x : ↥(cube m) => a + wrap N x.val) η (atPoint X) (t, p)

theorem atPoint_implant (hN : 2 * m < N) (a : Point N) (X : Path N)
    (η : ↥(cube m) → Bool) (x : ↥(cube m)) :
    atPoint (implant a m X η) (a + wrap N x.val) = η x := by
  have hi : Function.Injective (fun y : ↥(cube m) => a + wrap N y.val) := by
    intro y z he
    exact Subtype.ext (wrap_inj hN y.property z.property (add_left_cancel he))
  exact hi.extend_apply η (atPoint X) x

theorem atPoint_implant_outside (X : Path N) (η : ↥(cube m) → Bool)
    {p : Point N} (hp : p ∉ block a m) :
    atPoint (implant a m X η) p = atPoint X p := by
  have hn : ¬ ∃ x : ↥(cube m), a + wrap N x.val = p := by
    rintro ⟨x, he⟩
    exact hp ⟨x.val, x.property, he.symm⟩
  exact Function.extend_apply' (f := fun x : ↥(cube m) => a + wrap N x.val) η (atPoint X) p hn

/-- Every spin pattern on a cube shorter than the period occurs in some
periodic sample, including cubes that overlap the coordinate origins. -/
theorem sample_realize (hN : 2 * m < N) (a : Point N) (σ : State) :
    ∃ X : Path N, ∀ x ∈ cube m, sample a X x = σ x := by
  refine ⟨implant a m (fun _ _ => false) (fun y => σ y.val), ?_⟩
  intro x hx
  exact atPoint_implant hN a (fun _ _ => false) (fun y => σ y.val) ⟨x, hx⟩

theorem sample_implant (hN : 2 * (m + 2) < N) (a : Point N) (X : Path N)
    (η : ↥(cube m) → Bool) {p : Loc} (hp : p ∈ cube (m + 2)) :
    sample a (implant a m X η) p = fill m (sample a X) η p := by
  by_cases he : p ∈ cube m
  · rw [fill, dite_eq_left he]
    exact atPoint_implant (m := m) (by omega) a X η ⟨p, he⟩
  rw [fill, dite_eq_right he]
  apply atPoint_implant_outside
  rintro ⟨y, hy, hy'⟩
  exact he ((wrap_inj hN hp (cube_mono (by omega) hy) (add_left_cancel hy')).symm ▸ hy)

/-- Projection onto the exterior configuration, used to group a finite
sum by the spins held fixed in the conditional test. -/
def outside (a : Point N) (m : ℕ) (X : Path N) : (↥(block a m)ᶜ) → Bool :=
  fun p => atPoint X p.val

theorem outside_eq {X Y : Path N} :
    outside a m X = outside a m Y ↔
      ∀ p ∈ (block a m)ᶜ, atPoint X p = atPoint Y p :=
  ⟨fun e p hp => congrFun e ⟨p, hp⟩, fun e => funext fun p => e p.val p.property⟩

theorem outside_implant (a : Point N) (m : ℕ) (X : Path N) (η : ↥(cube m) → Bool) :
    outside a m (implant a m X η) = outside a m X :=
  outside_eq.mpr fun _ hp => atPoint_implant_outside X η hp

theorem implant_outside {X Y : Path N} (he : outside a m Y = outside a m X) :
    implant a m X (fun z => sample a Y z.val) = Y := by
  funext t p
  change atPoint (implant a m X (fun z => sample a Y z.val)) (t, p) = atPoint Y (t, p)
  by_cases hp : (t, p) ∈ block a m
  · obtain ⟨z, hz, e⟩ := hp
    rw [e]
    change Function.extend (fun x : ↥(cube m) => a + wrap N x.val)
      (fun x => atPoint Y (a + wrap N x.val)) (atPoint X) (a + wrap N z) = _
    have hf : Function.FactorsThrough (fun x : ↥(cube m) => atPoint Y (a + wrap N x.val))
        (fun x => a + wrap N x.val) := fun _ _ eq => congrArg (atPoint Y) eq
    exact hf.extend_apply (atPoint X) ⟨z, hz⟩
  rw [atPoint_implant_outside X _ hp]
  exact (outside_eq.mp he _ hp).symm

variable [NeZero N]

open scoped Classical in
/-- A sum on a fixed exterior is a sum over unconstrained cube fillings. -/
theorem sum_on_exterior (hN : 2 * m < N) (a : Point N) (X : Path N) (f : Path N → ℝ) :
    (∑ Y : Path N with outside a m Y = outside a m X, f Y) =
      ∑ η : ↥(cube m) → Bool, f (implant a m X η) := by
  symm
  refine Finset.sum_bij' (fun η _ => implant a m X η)
    (fun Y _ z => sample a Y z.val) ?_ ?_ ?_ ?_ ?_
  · exact fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside_implant _ _ _ η⟩
  · exact fun _ _ => Finset.mem_univ _
  · intro η _
    exact funext (atPoint_implant hN a X η)
  · intro Y hY
    exact implant_outside (Finset.mem_filter.mp hY).2
  exact fun _ _ => rfl

end StressTensor.IsingIII.Conservation.Lattice
