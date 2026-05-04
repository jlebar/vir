/-!
Like the Rust slotmap library.
-/

namespace Vir.Data

class SlotmapKey where

-- TODO: Rename kv to α and β.
structure Slotmap {k v : Type} where
  slots : Array (Option v)

  def get? (self : Slotmap k v) (key : k) : Option v :=
    self.getD key Option.none

  def getD (self : Slotmap k v) (key : k) (default : v) : v :=
    self.slots.getD key.toNat default

  def get! (self : Slotmap k v) (key : k) : v :=
    self.getD key (panic! "Slotmap.get!: key not found")

  def add (self : Slotmap k v) (value : v) : (Slotmap k v × k) :=
    let key : k := ⟨self.slots.size⟩
    (self.set key value, key)

  def contains (self : Slotmap k v) (key : k) : Prop :=
    isSome (self.get? key)

  def set (self : Slotmap k v) (key : k) (self.contains key) then
    { self with slots := self.slots.set key.toNat (some value) }

  def set! (self : Slotmap k v) (key : k) (value : v) : Slotmap k v :=
    if self.contains key then
      self.set key value
    else
      panic! "Slotmap.set!: key not found"

  def erase (self : Slotmap k v) (key : k) (self.contains key) then
    { self with slots := self.slots.set key.toNat none }

  def erase! (self : Slotmap k v) (key : k) : Slotmap k v :=
    if self.contains key then
      { self with slots := self.slots.set key.toNat none }
    else
      panic! "Slotmap.remove!: key not found"

end Vir.Data
