import data.bool

open classical

variables {A : Type}
variables {PP : A -> Prop}

theorem ex6q05 : ¬ (∀ x : A, PP x) → ∃ x : A, ¬ PP x :=
begin
  assume h,
  have h1 : (∃ x : A, ¬ PP x) ∨ ¬ (∃ x : A, ¬ PP x), from em (∃ x : A, ¬ PP x),
  cases h1 with h2 h2,
  exact h2,
  apply h,
  assume x,
  apply raa,
  assume h3 : ¬ PP x,
  apply h2,
  existsi x,
  exact h3,
end
