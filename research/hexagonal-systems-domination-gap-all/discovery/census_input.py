import json
for mode in json.load(open('certificate.json'))['modes']:
    for table in ['unary','binary']:
        for row in mode[table]:
            for s,c in row:
                print(mode['labels'].index(s),c)
