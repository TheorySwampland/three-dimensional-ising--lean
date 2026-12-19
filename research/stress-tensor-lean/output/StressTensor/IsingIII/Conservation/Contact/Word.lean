module

public import StressTensor.IsingIII.Conservation.Contact.Move

/-! # Ordered layer products in a finite time interval -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N k r : ℕ} [NeZero N] {β : ℝ}
  {a : Site N} {t : ZMod N} {g : Test N}

/-- A time-ordered product on consecutive layers. -/
def portion (k : ℕ) (f : ℕ → Layer N) (t : ZMod N) (X : Path N) : ℝ :=
  ∏ j ∈ Finset.range k, f j (X (t+j))

def Slice.word (L : Slice N β) : ℕ → (ℕ → Layer N) → Op (Site N)
  | 0, _ => 1
  | k+1, f => layerDiag (f 0) * L.push (L.word k (fun j => f (j+1)))

def LayerLocal (a : Site N) (r : ℕ) (f : Layer N) : Prop :=
  ∀ x y, Set.EqOn x y (patch a r) → f x = f y

theorem LayerLocal.diag {f : Layer N} (hf : LayerLocal a r f) :
    Confined (patch a r) (layerDiag f) :=
  confined_diag (fun x y e => congrArg Complex.ofReal (hf x y e))

theorem Slice.word_confined (L : Slice N β) (hN : 1 < N) (k : ℕ) {f : ℕ → Layer N}
    (hf : ∀ j, LayerLocal a r (f j)) : Confined (patch a (r+k)) (L.word k f) := by
  induction k generalizing f with
  | zero => exact confined_one _
  | succ k ih =>
    rw [Slice.word, ← Nat.add_assoc]
    exact ((hf 0).diag.mono (patch_mono (by omega))).mul
      (L.push_confined hN (ih (fun j => hf (j+1))))

theorem Distant.comm {f : Layer N} {A : Op (Site N)} (hf : Distant a r f)
    (ha : Confined (patch a r) A) : A * layerDiag f = layerDiag f * A :=
  ha.comm_diag (fun x y e => congrArg Complex.ofReal (hf x y e))

omit [NeZero N] in
theorem Avoids.head (hg : Avoids g t (k+1) a r) : Distant a r (g t) := by
  simpa using hg 0 (Nat.succ_pos _)

omit [NeZero N] in
theorem Avoids.tail (hg : Avoids g t (k+1) a (r+1)) (hk : k < N) (f : Layer N) :
    Avoids (attach g t f) (t+1) k a r := by
  intro j hj
  rw [attach_other (next_ne t (by omega : j+1 < N)), add_assoc, add_comm (1 : ZMod N),
    ← Nat.cast_succ]
  intro x y he
  exact hg (j+1) (by omega) x y fun _ hi => he (fun hp => hi (patch_mono (Nat.le_succ _) hp))

omit [NeZero N] in
theorem portion_succ (k : ℕ) (f : ℕ → Layer N) (t : ZMod N) (X : Path N) :
    portion (k+1) f t X = f 0 (X t) * portion k (fun j => f (j+1)) (t+1) X := by
  rw [portion, Finset.prod_range_succ', portion, Nat.cast_zero, add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    rw [Nat.cast_succ, ← add_assoc, add_right_comm]

/-- Distant observations at each layer can stay in the external test
while the entire local word is moved to its initial time. -/
theorem Slice.word_pair (L : Slice N β) (hN : 1 < N) (hk : k ≤ N)
    {f : ℕ → Layer N} (hf : ∀ j, LayerLocal a r (f j))
    (hg : Avoids g t k a (r+k)) :
    L.pair t g (L.word k f) =
      (total β (fun X => factors g X * portion k f t X) : ℂ) := by
  induction k generalizing f t g with
  | zero => simpa [Slice.word, portion] using L.pair_one t g
  | succ k ih =>
    rw [← Nat.add_assoc] at hg
    have htail : ∀ j, LayerLocal a r ((fun n => f (n+1)) j) := fun j => hf (j+1)
    have hconf := L.push_confined hN (L.word_confined hN k htail)
    rw [Slice.word, L.peel t g _ _ (hg.head.comm hconf), ih (by omega) htail
      (hg.tail (by omega) _)]
    apply congrArg Complex.ofReal
    apply congrArg (total β)
    funext X
    rw [factors_attach, portion_succ, mul_comm (f 0 (X t)), mul_assoc]

end StressTensor.IsingIII.Conservation.Lattice
