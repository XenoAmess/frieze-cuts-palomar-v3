module
public import Engine
@[expose] public section
open Sorting Recursion Registers
namespace PackD
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
def slice61 : List Code := [(7,122112221211112211211)]
private theorem test61 : slice61.all (check address value) := by decide +kernel
def slice62 : List Code := [(7,122112221211211111111),(7,122112221211211211111)]
private theorem test62 : slice62.all (check address value) := by decide +kernel
def slice63 : List Code := [(7,122112221212111111221)]
private theorem test63 : slice63.all (check address value) := by decide +kernel
def slice64 : List Code := [(7,122112222111121211111)]
private theorem test64 : slice64.all (check address value) := by decide +kernel
def slice65 : List Code := [(7,122112222112111111211),(7,122121221211211211111)]
private theorem test65 : slice65.all (check address value) := by decide +kernel
def slice66 : List Code := [(7,122121222111111111111),(7,122121222111121211111)]
private theorem test66 : slice66.all (check address value) := by decide +kernel
def slice67 : List Code := [(7,122121222112111111111),(7,122121222112111111211),(7,122122122212211111111),(7,122122221211211211111),(7,122122222111111111111)]
private theorem test67 : slice67.all (check address value) := by decide +kernel
def slice68 : List Code := [(7,122122222111121211111),(7,122122222112111111111),(7,122122222112111111211),(7,122122222121121211111),(7,122122222122111111211),(7,122122222122121211111),(7,122122222122121211211),(7,122122222211212221111),(7,122122222212112211211),(7,122122222212211111111),(7,122211112212111111111)]
private theorem test68 : slice68.all (check address value) := by decide +kernel
def slice69 : List Code := [(7,122211122111121111111),(7,122211221111111111111)]
private theorem test69 : slice69.all (check address value) := by decide +kernel
def slice70 : List Code := [(7,122211222111111111111),(7,122211222111111111112)]
private theorem test70 : slice70.all (check address value) := by decide +kernel
def slice71 : List Code := [(7,122211222111121111111),(7,122211222112111111111)]
private theorem test71 : slice71.all (check address value) := by decide +kernel
def slice72 : List Code := [(7,122211222112111111112),(7,122212112212111111111),(7,122212112222121211111),(7,122212122111121111111),(7,122212122121221121111),(7,122212122211122211111),(7,122212122211212121111),(7,122212122211221112111),(7,122212122212211111111),(7,122212122212211111112),(7,122212212212111111111),(7,122212222111112121211),(7,122212222111121111111),(7,122212222111121211111),(7,122212222111121211112),(7,122212222211111111111),(7,122212222211121211111),(7,122212222211122211111),(7,122212222211212121111),(7,122212222212111111111),(7,122221112212111111111),(7,122221112222111111111),(7,122221112222121211111),(7,122221121222211111111),(7,122221122211112111111)]
private theorem test72 : slice72.all (check address value) := by decide +kernel
def slice73 : List Code := [(7,122221122211122211111),(7,122221122211221112111),(7,122221122212112111111),(7,122221122212211111111),(7,122221212212111111111),(7,122221221111111111111),(7,122221221121121211111),(7,122221221122111111211),(7,122221221211112211111),(7,122221221212111111121),(7,122221222111111111111),(7,122221222111121211111),(7,122221222112111111111),(7,211111111111111111111),(7,211121112112111111111)]
private theorem test73 : slice73.all (check address value) := by decide +kernel
def slice74 : List Code := [(7,211122111222211211111),(7,211122112112111111111)]
private theorem test74 : slice74.all (check address value) := by decide +kernel
def slice75 : List Code := [(7,211122112122121211111)]
private theorem test75 : slice75.all (check address value) := by decide +kernel
def slice76 : List Code := [(7,211122122111122211111)]
private theorem test76 : slice76.all (check address value) := by decide +kernel
def slice77 : List Code := [(7,211122122111212121111),(7,211122122112211111111)]
private theorem test77 : slice77.all (check address value) := by decide +kernel
def slice78 : List Code := [(7,211122212112111111111),(7,211212121212211111111)]
private theorem test78 : slice78.all (check address value) := by decide +kernel
def slice79 : List Code := [(7,211212122112121111111),(7,211212221111121211111)]
private theorem test79 : slice79.all (check address value) := by decide +kernel
def slice80 : List Code := [(7,211212221112111111211),(7,211221121212211111111)]
private theorem test80 : slice80.all (check address value) := by decide +kernel
def certified : {l : List Code // l.all (check address value)} :=
  ⟨[slice61,slice62,slice63,slice64,slice65,slice66,slice67,slice68,slice69,slice70,slice71,slice72,slice73,slice74,slice75,slice76,slice77,slice78,slice79,slice80].flatten,by
    simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_true,
      test61,test62,test63,test64,test65,test66,test67,test68,test69,test70,test71,test72,test73,test74,test75,test76,test77,test78,test79,test80]⟩
end PackD
