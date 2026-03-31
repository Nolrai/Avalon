
import Batteries
import Mathlib.Order.Notation
import Mathlib.Order.Lattice
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Batteries.Data.Fin.Fold

notation "exi" x " in " F ", " P => F ⊓ Filter.principal {x | P} ≠ ⊥

def Ext (F : Filter α) : Set α := setOf (λ x => Filter.principal {x} ≤ F)

theorem Ext_principal (S : Set α) : Ext (Filter.principal S) = S := by
  ext x
  simp [Ext]

theorem nontrivial : ∃ (F : Filter ℕ), exi x in F, ∀ y ∈ Ext F, y ≤ x := by
  exists Filter.cofinite
  simp [ Filter.inf_eq_bot_iff]
  intros S S_cofinite T T_in
  simp [Ext] at T_in
  have T_univ : T = Set.univ := by
    ext n
    simp
    apply T_in
    simp
    intros y y_In
    exfalso
    simp [Filter.le_cofinite_iff_compl_singleton_mem] at y_In
  simp only [T_univ, Set.inter_univ]
  clear T T_in T_univ
  revert S_cofinite
  have : S.Infinite → S.Nonempty := by
    rw [← Set.infinite_coe_iff, ← Set.nonempty_coe_sort]
    intros h
    apply @Infinite.nonempty
  intros S_cofinite
  simp [← ne_eq]
  symm
  rw [← Set.nonempty_iff_empty_ne]
  apply this
  apply Set.infinite_of_finite_compl S_cofinite

