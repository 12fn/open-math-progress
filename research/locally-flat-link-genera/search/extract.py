import openpyxl,json,collections
it=openpyxl.load_workbook('sources/table.xlsx',read_only=True,data_only=True).active.values
h=next(it);print(h);next(it)
ds=[dict(zip(h,r)) for r in it if r[0]]
print(len(ds),collections.Counter(str(d['topological_four_genus']) for d in ds))
sel=[d for d in ds if '[' in str(d['topological_four_genus'])]
print(len(sel))
print({k:v for k,v in sel[0].items() if len(str(v))<180})
json.dump(sel,open('selected.json','w'),default=str)
